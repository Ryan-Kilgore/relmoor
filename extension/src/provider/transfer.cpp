#include "provider/provider_state.hpp"

namespace harness::provider_internal {
std::string_view read_api_error(json::Pool &pool, std::string_view body) {
    return provider_error_code(json::member(pool.read(body, max_document), "error"));
}

std::string_view trim(std::string_view value) {
    constexpr std::string_view whitespace = " \t\r\n";
    const auto from = value.find_first_not_of(whitespace);
    return from == value.npos ? std::string_view{} : value.substr(from, value.find_last_not_of(whitespace) - from + 1);
}

bool ascii_iequal(std::string_view lhs, std::string_view rhs) {
    const auto lower = [](char c) { return c >= 'A' && c <= 'Z' ? c - 'A' + 'a' : c; };
    return lhs.size() == rhs.size() &&
           std::equal(lhs.begin(), lhs.end(), rhs.begin(), [&](char a, char b) { return lower(a) == lower(b); });
}

unsigned retry_delay(std::string_view header) {
    unsigned seconds = 0;
    const auto [ptr, error] = std::from_chars(header.data(), header.data() + header.size(), seconds);
    if (error == std::errc{} && ptr == header.data() + header.size()) return seconds;
    if (header.size() > 64 || header.empty()) return 0;
    char date[65]{};
    std::ranges::copy(header, date);
    const auto deadline = curl_getdate(date, nullptr);
    const auto now = std::time(nullptr);
    if (deadline <= now) return 0;
    return std::min<std::uintmax_t>(deadline - now, std::numeric_limits<unsigned>::max());
}

Transfer::~Transfer() {
    easy.reset();
    if (mode == HttpMode::oauth) {
        OPENSSL_cleanse(payload.data(), payload.size());
        OPENSSL_cleanse(body.data(), body.size());
    }
    for (auto *node = headers.get(); node; node = node->next)
        if (std::string_view(node->data).starts_with("Authorization:"))
            OPENSSL_cleanse(node->data, std::strlen(node->data));
}

bool Transfer::header(const char *value) {
    if (auto *list = curl_slist_append(headers.get(), value)) {
        headers.release(); // curl_slist_append retains the existing nodes.
        headers.reset(list);
        return true;
    }
    return false;
}

std::size_t Transfer::write(char *data, std::size_t size, std::size_t items, void *context) noexcept {
    auto &self = *static_cast<Transfer *>(context);
    const auto count = size * items;
    try {
        if (self.sse && self.status >= 200 && self.status < 300) {
            if (!*self.allow_inference || self.sse->has_delta()) {
                self.paused = true;
                return CURL_WRITEFUNC_PAUSE;
            }
        }
        if (self.sse && !self.compact && self.status >= 200 && self.status < 300) {
            self.sse->consume(self.json_pool, {data, count}, self.retry);
            if (self.sse->terminal && self.sse->terminal->error.kind != Failure::KIND_UNSPECIFIED) return 0;
        } else {
            const auto limit = self.status >= 200 && self.status < 300 ? self.success_body_limit : max_control_response;
            if (count > limit - self.body.size()) {
                self.limit = true;
                return 0;
            }
            self.body.append(data, count);
        }
        return count;
    } catch (...) {
        return 0;
    }
}

std::size_t Transfer::read_header(char *data, std::size_t size, std::size_t items, void *context) noexcept {
    auto &self = *static_cast<Transfer *>(context);
    const std::size_t count = size * items;
    try {
        const std::string_view raw(data, count);
        if (raw.starts_with("HTTP/")) {
            if (const auto space = raw.find(' '); space != raw.npos && raw.size() >= space + 4) {
                const auto first = raw.data() + space + 1;
                if (const auto [end, error] = std::from_chars(first, first + 3, self.status);
                    end != first + 3 || error != std::errc{})
                    return 0;
                self.retry = 0;
                self.compact = false;
            }
        } else if (const auto colon = raw.find(':'); colon != raw.npos) {
            const auto key = raw.substr(0, colon);
            const auto value = trim(raw.substr(colon + 1));
            if (ascii_iequal(key, "Retry-After")) {
                if (!value.empty()) self.retry = retry_delay(value);
            } else if (self.sse && ascii_iequal(key, "Content-Type")) {
                const auto media = trim(value.substr(0, value.find(';')));
                self.compact = ascii_iequal(media, "application/json") ||
                               (media.size() > 5 && ascii_iequal(media.substr(media.size() - 5), "+json"));
            }
        }
        return count;
    } catch (...) {
        return 0;
    }
}
std::optional<Error> transport_failure(const Transfer &request, CURLcode status, json::Pool &pool) {
    if (request.status >= 300 && (status == CURLE_OK || request.limit || request.status == 401 ||
                                  request.status == 402 || request.status == 429)) {
        const auto code = request.limit ? std::string_view{} : read_api_error(pool, request.body);
        return api_failure(request.status, code, request.retry);
    }
    if (request.limit) return failure(Failure::PROVIDER, "Provider exceeded the HTTP response size limit.");
    if (status == CURLE_OPERATION_TIMEDOUT)
        return failure(Failure::UNAVAILABLE, "The provider request reached its deadline.");
    if (status == CURLE_PEER_FAILED_VERIFICATION || status == CURLE_SSL_CONNECT_ERROR)
        return failure(Failure::UNAVAILABLE, "Provider HTTPS verification or negotiation failed.");
    if (status != CURLE_OK) return failure(Failure::UNAVAILABLE, "The provider HTTPS connection could not complete.");
    if (request.status < 200) return failure(Failure::PROVIDER, "Provider did not return a final HTTP response.");
    return {};
}
} // namespace harness::provider_internal

namespace harness {
Provider::Impl::~Impl() {
    if (!detach_failed_) {
        for (auto &[easy, request] : active_)
            if (sockets_.remove(easy) != CURLM_OK) break;
    }
    sockets_.close_multi();
    active_.clear();
}

void Provider::Impl::cancel(std::uint64_t execution) {
    if (auto pending = inference(execution); pending != inferences_.end()) {
        std::erase_if(load_queue_, [execution](const auto &load) { return load.execution == execution; });
        if (auto *easy = pending->easy; easy && !detach(easy)) return;
        Result result(memory_);
        result.error = failure(Failure::CONFLICT, "The provider inference was canceled.");
        finish(execution, std::move(result));
        return;
    }
}

bool Provider::Impl::progress(MonoTime now, bool allow_inference) {
    if (fault_) return false;
    allow_inference_ = allow_inference;
    if (fault_) return false;
    const auto clock = Clock::now();
    std::erase_if(attempts_, [&](const auto &attempt) { return attempt.oauth.deadline <= clock; });
    drain();
    if (fault_) return false;
    for (unsigned i = 0; i < 8; ++i) {
        if (sockets_.failed()) {
            fault_ = "provider HTTP reactor failed";
            return false;
        }
        bool resumed = false;
        if ((i % 2 == 0) || !sockets_.ready(now)) {
            auto first = active_.end(), paused = active_.end();
            for (auto it = active_.begin(); it != active_.end(); ++it) {
                const auto &t = it->second;
                if (!t.paused || (!allow_inference_ && t.sse)) continue;
                if (first == active_.end() || t.serial < first->second.serial) first = it;
                if (t.serial > last_resumed_ && (paused == active_.end() || t.serial < paused->second.serial)) paused = it;
            }
            if (paused == active_.end()) paused = first;
            if (paused != active_.end()) {
                auto &request = paused->second;
                last_resumed_ = request.serial;
                request.paused = false;
                if (const auto code = sockets_.resume(paused->first); code != CURLE_OK) request.completion = code;
                resumed = true;
            }
        }
        if (!resumed && !sockets_.step(now)) break;
        drain();
        if (fault_) return false;
        now = monotonic_now();
    }
    return sockets_.ready(now) || std::any_of(active_.begin(), active_.end(), [this](const auto &entry) {
               return entry.second.paused && (allow_inference_ || !entry.second.sse);
           });
}

void Provider::Impl::drain() {
    while (const auto *message = sockets_.info()) {
        if (message->msg == CURLMSG_DONE) {
            if (auto entry = active_.find(message->easy_handle); entry != active_.end())
                entry->second.completion = message->data.result;
        }
    }
    // Never call controller code inside a libcurl callback. Callbacks here
    // may cancel an inference or start another transfer on the same worker.
    std::array<std::pair<CURL *, std::uint64_t>, transfer_limit> ready;
    auto end = ready.begin();
    for (auto &[easy, request] : active_) {
        if ((!request.sse || allow_inference_) &&
            (request.completion || (request.sse && (request.sse->terminal || request.sse->has_delta()))))
            *end++ = {easy, request.serial};
    }
    for (auto entry = ready.begin(); entry != end; ++entry) {
        const auto [easy, serial] = *entry;
        auto found = active_.find(easy);
        if (found == active_.end() || found->second.serial != serial) continue;
        auto &request = found->second;
        if (!request.sse) {
            auto completed = detach(easy);
            if (!completed) return;
            auto &finished = completed->mapped();
            finished.done(finished, *finished.completion);
            if (fault_) return;
            continue;
        }
        drain(easy, serial);
        if (fault_) return;
    }
}

std::expected<CURL *, Provider::Impl::TransferStartError>
Provider::Impl::start(const std::pmr::string &url, std::pmr::string payload, std::string_view bearer, const char *content_type,
                      std::uint64_t execution, std::size_t body_limit, HttpMode mode, std::string_view ca,
                      const char *protocol) {
    const auto early = [&](TransferStartError error) {
        if (mode == HttpMode::oauth) OPENSSL_cleanse(payload.data(), payload.size());
        return std::unexpected(error);
    };
    if (fault_ || sockets_.failed() || active_.size() >= transfer_limit) return early(TransferStartError::capacity);
    Transfer::Easy init(curl_easy_init());
    if (!init) return early(TransferStartError::easy_init);
    auto *easy = init.get();
    auto inserted = active_
                        .try_emplace(easy, std::move(init), execution, std::move(payload), body_limit, &allow_inference_,
                                     json_pool_, mode, arguments_, memory_)
                        .first;
    auto &transfer = inserted->second;
    const auto reject = [this, inserted](TransferStartError error) {
        active_.erase(inserted);
        return std::unexpected(error);
    };
    if (!transfer.header(execution ? "Accept: text/event-stream, application/json" : "Accept: application/json") ||
        (content_type && !transfer.header(content_type)))
        return reject(TransferStartError::configuration);
    if (!bearer.empty()) {
        std::pmr::string authorization(&memory_);
        constexpr std::string_view prefix = "Authorization: Bearer ";
        authorization.reserve(prefix.size() + bearer.size());
        authorization.append(prefix).append(bearer);
        const bool ok = transfer.header(authorization.c_str());
        OPENSSL_cleanse(authorization.data(), authorization.size());
        if (!ok) return reject(TransferStartError::configuration);
    }
    const auto set = [easy](CURLoption option, auto value) {
        return curl_easy_setopt(easy, option, value) == CURLE_OK;
    };
    if (!configure_http(easy, url.c_str(), protocol ? protocol : endpoints_.protocol, 10000L,
                        execution ? 300000L : 30000L) ||
        !set(CURLOPT_HTTPHEADER, transfer.headers.get()) || !set(CURLOPT_WRITEFUNCTION, &Transfer::write) ||
        !set(CURLOPT_WRITEDATA, &transfer) || !set(CURLOPT_HEADERFUNCTION, &Transfer::read_header) ||
        !set(CURLOPT_HEADERDATA, &transfer))
        return reject(TransferStartError::configuration);
    if (!set(CURLOPT_DISALLOW_USERNAME_IN_URL, 1L)) return reject(TransferStartError::configuration);
    if (!ca.empty()) {
        const curl_blob blob{const_cast<char *>(ca.data()), ca.size(), CURL_BLOB_COPY};
        if (!set(CURLOPT_CAINFO_BLOB, &blob)) return reject(TransferStartError::configuration);
    }
    if (content_type && (!set(CURLOPT_POST, 1L) || !set(CURLOPT_POSTFIELDS, transfer.payload.data()) ||
                         !set(CURLOPT_POSTFIELDSIZE_LARGE, static_cast<curl_off_t>(transfer.payload.size()))))
        return reject(TransferStartError::configuration);
    transfer.serial = ++serial_;
    if (sockets_.add(easy) != CURLM_OK) return reject(TransferStartError::multi_add);
    return easy;
}

std::expected<Provider::Impl::Transfers::node_type, CURLMcode> Provider::Impl::detach(CURL *easy) {
    const auto result = sockets_.remove(easy);
    if (result != CURLM_OK) {
        detach_failed_ = true;
        fault_ = "cannot detach provider HTTP transfer";
        return std::unexpected(result);
    }
    return active_.extract(easy);
}
} // namespace harness
