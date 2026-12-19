#include "provider/provider_state.hpp"

namespace harness::provider_internal {
std::uint64_t unix_time() {
    return std::chrono::duration_cast<std::chrono::seconds>(
        std::chrono::system_clock::now().time_since_epoch()).count();
}

bool alnum(char c) {
    return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}

bool opaque(std::string_view s, std::size_t max) {
    return !s.empty() && s.size() <= max && std::all_of(s.begin(), s.end(), [](unsigned char c) {
        return c >= '!' && c <= '~';
    });
}

bool displayable(std::string_view s, std::size_t max) {
    return !s.empty() && s.size() <= max && std::none_of(s.begin(), s.end(), [](unsigned char c) {
        return c < ' ' || c == 0x7f;
    });
}

bool client_id(std::string_view s) {
    return s != registration && opaque(s, 256);
}

bool has_scope(std::string_view value, std::string_view scope) {
    while (!value.empty()) {
        const auto separator = value.find(' ');
        if (value.substr(0, separator) == scope) return true;
        if (separator == value.npos) break;
        value.remove_prefix(separator + 1);
    }
    return false;
}

bool usable_scopes(std::string_view value) {
    return has_scope(value, "chatgpt.tokens.use.direct") && has_scope(value, "resource.invoke") &&
           has_scope(value, "offline_access") && has_scope(value, "openid");
}

bool equal_secret(std::string_view a, std::string_view b) {
    return a.size() == b.size() && CRYPTO_memcmp(a.data(), b.data(), a.size()) == 0;
}

std::pmr::string base64url(std::span<const unsigned char> data, std::pmr::memory_resource &memory) {
    std::pmr::string result(4 * ((data.size() + 2) / 3) + 1, '\0', &memory);
    const int count = EVP_EncodeBlock(reinterpret_cast<unsigned char *>(result.data()), data.data(), data.size());
    result.resize(count);
    while (!result.empty() && result.back() == '=') result.pop_back();
    for (char &c : result) {
        if (c == '+') c = '-';
        if (c == '/') c = '_';
    }
    return result;
}

std::pmr::string random_value(std::pmr::memory_resource &memory) {
    std::array<unsigned char, 32> random;
    if (RAND_bytes(random.data(), random.size()) != 1) return std::pmr::string(&memory);
    return base64url(random, memory);
}

std::pmr::string pkce_challenge(std::string_view verifier, std::pmr::memory_resource &memory) {
    std::array<unsigned char, 32> digest;
    unsigned count = 0;
    if (EVP_Digest(verifier.data(), verifier.size(), digest.data(), &count, EVP_sha256(), nullptr) != 1 ||
        count != digest.size()) return std::pmr::string(&memory);
    return base64url(digest, memory);
}


std::pmr::string form(std::initializer_list<std::pair<std::string_view, std::string_view>> values,
                      std::pmr::memory_resource &memory) {
    constexpr std::string_view hex = "0123456789ABCDEF";
    std::pmr::string encoded(&memory);
    for (const auto &[key, value] : values) {
        if (!encoded.empty()) encoded.push_back('&');
        encoded.append(key);
        encoded.push_back('=');
        for (unsigned char c : value) {
            if (alnum(c) || c == '-' || c == '_' || c == '.' || c == '~') encoded.push_back(c);
            else {
                encoded.push_back('%');
                encoded.push_back(hex[c >> 4]);
                encoded.push_back(hex[c & 15]);
            }
        }
    }
    return encoded;
}


bool invalid_refresh(std::string_view code) {
    return code == "invalid_grant" || code == "invalid_refresh_token" || code == "token_expired" ||
           code == "refresh_token_expired" || code == "refresh_token_invalidated" || code == "refresh_token_reused";
}

template <std::size_t N>
bool store_field(char (&destination)[N], std::string_view value) {
    if (value.size() >= N) return false;
    OPENSSL_cleanse(destination, N);
    if (!value.empty()) std::memcpy(destination, value.data(), value.size());
    return true;
}


bool decode_token_response(json::Value value, HarnessCredential &out, bool renewal) {
    if (!value.is_object()) return false;
    const auto token_type = json::text(value, "token_type");
    const auto access_field = json::member(value, "access_token");
    const auto refresh_field = json::member(value, "refresh_token");
    const auto scope_field = json::member(value, "scope");
    const auto access = json::string(access_field).value_or(std::string_view{});
    const auto refresh = !refresh_field && renewal ? std::string_view(out.refresh_token)
        : json::string(refresh_field).value_or(std::string_view{});
    const auto id = json::text(value, "id_token");
    const auto grant = scope_field ? json::string(scope_field).value_or(std::string_view{})
        : std::string_view(out.scope);
    const auto expires = json::integer<std::uint64_t>(value, "expires_in").value_or(0);
    const auto raw_earliest = json::member(value, "earliest_refresh_at");
    const auto earliest = raw_earliest ? json::integer<std::int64_t>(raw_earliest)
                                      : std::optional<std::int64_t>(0);
    if (grant.size() > HARNESS_SCOPE_TEXT_MAX || !has_scope(grant, "openid") ||
        !std::ranges::all_of(grant, [](unsigned char ch) { return ch >= ' ' && ch <= '~'; }) ||
        !earliest || *earliest < 0 || (!renewal && !opaque(id, HARNESS_TOKEN_MAX))) return false;
    const bool identity_only = !renewal && !usable_scopes(grant) && !access_field && !refresh_field;
    if (!identity_only && ((token_type != "Bearer" && token_type != "bearer") ||
        !opaque(access, HARNESS_TOKEN_MAX) || !expires || expires > 86400 ||
        (refresh_field && !opaque(refresh, HARNESS_TOKEN_MAX)) ||
        (has_scope(grant, "offline_access") && !opaque(refresh, HARNESS_TOKEN_MAX)))) return false;
    // A renewal authenticates the existing account by its refresh token; it
    // must not replace the previously verified signed identity or subject.
    if (!renewal && !store_field(out.id_token, id)) return false;
    if (!store_field(out.access_token, access) || ((!renewal || refresh_field) &&
        !store_field(out.refresh_token, refresh)) || (scope_field && !store_field(out.scope, grant))) return false;
    out.expires = identity_only ? 0 : unix_time() + expires;
    out.earliest_refresh = identity_only ? 0 : static_cast<std::uint64_t>(*earliest);
    return true;
}

Id id(const std::uint8_t (&bytes)[16]) {
    Id result;
    std::copy_n(bytes, result.size(), result.begin());
    return result;
}

Error credential_failure(int status) {
    if (status == HARNESS_CREDENTIAL_MISSING)
        return failure(Failure::UNAUTHENTICATED, "No usable provider profile is configured for this owner.");
    if (status == HARNESS_CREDENTIAL_STALE)
        return failure(Failure::CONFLICT, "The provider profile changed. Retry with current credentials.");
    return failure(Failure::UNAVAILABLE, "Provider credential authority is temporarily unavailable.");
}

Error provider_busy() {
    return failure(Failure::UNAVAILABLE, "The provider is busy or temporarily unavailable.");
}

void fail(const Provider::Reply &reply, relmoor::wire::ControlReply response, Error error) {
    auto *wire = response.mutable_failure();
    wire->set_kind(error.kind);
    wire->set_detail(error.detail);
    if (error.retry_after_seconds) wire->set_retry_after_seconds(error.retry_after_seconds);
    wire->set_retryable(error.kind == Failure::UNAVAILABLE || error.kind == Failure::RATE_LIMIT);
    reply(std::move(response));
}

void account(relmoor::wire::ControlReply &response, const HarnessCredential *credential) {
    auto *account = response.mutable_account();
    if (!credential) return;
    if (credential->provider_kind == HARNESS_CREDENTIAL_OPENAI_COMPATIBLE) {
        account->set_signed_in(opaque(credential->bearer, HARNESS_BEARER_MAX));
        if (account->signed_in()) account->set_label("OpenAI-compatible");
    } else if (credential->id_token[0]) {
        account->set_signed_in(true);
        account->set_label(usable_scopes(credential->scope) ?
            "ChatGPT" : "ChatGPT (plan usage not authorized)");
    }
}

std::pmr::string provider_url(std::string_view base, std::string_view suffix,
                              std::pmr::memory_resource &memory) {
    std::pmr::string url(&memory);
    if (!base.starts_with("https://") || base.find_first_of("?#\\") != base.npos) return url;
    while (base.ends_with('/') && base.size() > 8) base.remove_suffix(1);
    if (base.size() <= 8) return url;
    url.reserve(base.size() + suffix.size());
    url.append(base).append(suffix);
    return url;
}

std::pmr::string oauth_host(const Provider::Scope &scope, std::pmr::memory_resource &memory) {
    std::array<unsigned char, 32> input, digest;
    std::copy(scope.owner.begin(), scope.owner.end(), input.begin());
    std::copy(scope.credential_id.begin(), scope.credential_id.end(), input.begin() + 16);
    unsigned count = 0;
    if (EVP_Digest(input.data(), input.size(), digest.data(), &count, EVP_sha256(), nullptr) != 1 ||
        count != digest.size()) return std::pmr::string(&memory);
    // The registration host identifier is stable for a PostgreSQL profile,
    // independent of process lifetime and of any v1 credential file.
    digest[6] = (digest[6] & 15) | 0x40;
    digest[8] = (digest[8] & 63) | 0x80;
    constexpr std::string_view hex = "0123456789abcdef";
    std::pmr::string host("urn:uuid:", &memory);
    host.reserve(45);
    for (unsigned i = 0; i < 16; ++i) {
        if (i == 4 || i == 6 || i == 8 || i == 10) host.push_back('-');
        host.push_back(hex[digest[i] >> 4]);
        host.push_back(hex[digest[i] & 15]);
    }
    return host;
}
} // namespace harness::provider_internal

namespace harness {
bool Provider::Impl::acquire(const Scope &scope) {
    if (!credentials_.load || scope.owner == Id{} ||
        std::ranges::find(jobs_, scope.owner) != jobs_.end()) return false;
    const auto free = std::ranges::find(jobs_, Id{});
    if (free == jobs_.end()) return false;
    *free = scope.owner;
    return true;
}

void Provider::Impl::release(const Scope &scope) {
    const auto entry = std::ranges::find(jobs_, scope.owner);
    if (entry != jobs_.end()) *entry = {};
    for (auto it = load_queue_.begin(); it != load_queue_.end(); ) {
        const auto cur = inference(it->execution);
        if (cur == inferences_.end() || cur->serial != it->serial) {
            it = load_queue_.erase(it);
            continue;
        }
        if (acquire(it->scope)) {
            const auto next = *it;
            load_queue_.erase(it);
            begin_load(next.scope, next.execution, next.serial);
            break;
        }
        ++it;
    }
}

void Provider::Impl::load(const Scope &scope, Access done) {
    credentials_.load(credentials_.context, scope, LoadDone{memory_, [scope, done = std::move(done)]
        (int status, const HarnessCredential *value) mutable {
        if (status != HARNESS_CREDENTIAL_OK) {
            done(nullptr, credential_failure(status));
            return;
        }
        if (!value || !value->credential_version || id(value->owner) != scope.owner ||
            id(value->credential_id) == Id{} ||
            (scope.credential_id != Id{} && id(value->credential_id) != scope.credential_id) ||
            (value->provider_kind != HARNESS_CREDENTIAL_OAUTH_CODEX &&
             value->provider_kind != HARNESS_CREDENTIAL_OPENAI_COMPATIBLE)) {
            done(nullptr, credential_failure(HARNESS_CREDENTIAL_INVALID));
            return;
        }
        done(value, {});
    }});
}

void Provider::Impl::update(OwnedCredential candidate, Access done) {
    if (!credentials_.update) {
        done(nullptr, credential_failure(HARNESS_CREDENTIAL_UNUSABLE));
        return;
    }
    const auto expected = candidate->credential_version;
    credentials_.update(credentials_.context, std::move(candidate), expected, UpdateDone{memory_, [expected, done = std::move(done)]
        (int status, std::uint64_t version, HarnessCredential *stored) mutable {
            if (status != HARNESS_CREDENTIAL_OK || !stored || version != expected + 1) {
                done(nullptr, credential_failure(status));
                return;
            }
            stored->credential_version = version;
            done(stored, {});
        }});
}

void Provider::Impl::access(const HarnessCredential &credential, Access done) {
    if (credential.provider_kind == HARNESS_CREDENTIAL_OPENAI_COMPATIBLE) {
        if (opaque(credential.bearer, HARNESS_BEARER_MAX)) done(&credential, {});
        else done(nullptr, credential_failure(HARNESS_CREDENTIAL_MISSING));
        return;
    }
    if (!credential.id_token[0]) {
        done(nullptr, credential_failure(HARNESS_CREDENTIAL_MISSING));
        return;
    }
    if (!usable_scopes(credential.scope) || !opaque(credential.refresh_token, HARNESS_TOKEN_MAX)) {
        done(nullptr, failure(Failure::FORBIDDEN, "ChatGPT plan usage has not been authorized."));
        return;
    }
    const auto now = unix_time();
    if (opaque(credential.access_token, HARNESS_TOKEN_MAX) && credential.expires > now &&
        (credential.expires - now > 60 || credential.earliest_refresh > now)) {
        done(&credential, {});
        return;
    }
    if (!credentials_.update || !client_id(credential.oauth_client) || credential.earliest_refresh > now) {
        done(nullptr, failure(Failure::UNAVAILABLE, "ChatGPT token renewal is not available yet."));
        return;
    }
    const auto started = start(endpoints_.token,
        form({{"grant_type", "refresh_token"}, {"client_id", credential.oauth_client},
              {"refresh_token", credential.refresh_token}, {"resource", resource}}, memory_), {},
        "Content-Type: application/x-www-form-urlencoded", 0, max_control_response, HttpMode::oauth);
    if (!started) {
        done(nullptr, provider_busy());
        return;
    }
    active_.at(*started).done = Transfer::Done{memory_, [this, candidate = copy_credential(credential, memory_), done = std::move(done)]
        (Transfer &request, CURLcode status) mutable {
            if (status == CURLE_OK && (request.status == 400 || request.status == 401) &&
                invalid_refresh(read_api_error(json_pool_, request.body))) {
                store_field(candidate->id_token, {});
                store_field(candidate->access_token, {});
                store_field(candidate->refresh_token, {});
                store_field(candidate->scope, {});
                candidate->expires = candidate->earliest_refresh = 0;
                update(std::move(candidate), Access{memory_, [done = std::move(done)](const HarnessCredential *value, Error stored) mutable {
                    if (value) stored = failure(Failure::UNAUTHENTICATED, "The ChatGPT session has ended. Sign in again.");
                    done(nullptr, std::move(stored));
                }});
            } else if (auto error = transport_failure(request, status, json_pool_)) {
                done(nullptr, std::move(*error));
            } else if (!decode_token_response(json_pool_.read(request.body, max_control_response), *candidate, true)) {
                done(nullptr, failure(Failure::PROVIDER, "ChatGPT returned an invalid token renewal response."));
            } else {
                update(std::move(candidate), Access{memory_, [done = std::move(done)](const HarnessCredential *value, Error stored) mutable {
                    if (value && !usable_scopes(value->scope)) {
                        done(nullptr, failure(Failure::FORBIDDEN, "ChatGPT plan usage has not been authorized."));
                        return;
                    }
                    done(value, std::move(stored));
                }});
            }
        }};
}

void Provider::Impl::control(const Scope &scope, const relmoor::wire::ControlRequest &request, Reply reply) {
    relmoor::wire::ControlReply response;
    response.set_request_id(request.request_id());
    if (request.has_login_result()) {
        const auto &result = request.login_result();
        if (!opaque(result.state(), 128) || result.code().size() > 8192 ||
            result.error().size() > 128 || result.issued_client_id().size() > 256) {
            fail(reply, std::move(response), failure(Failure::INVALID, "Invalid OAuth callback."));
            return;
        }
    } else if (!request.has_login_start() && !request.has_account_request() && !request.has_model_request()) {
        fail(reply, std::move(response), failure(Failure::INVALID, "Unknown provider request."));
        return;
    }
    if (!acquire(scope)) {
        fail(reply, std::move(response), provider_busy());
        return;
    }
    Reply complete{memory_, [this, scope, reply = std::move(reply)](relmoor::wire::ControlReply result) {
        release(scope);
        reply(std::move(result));
    }};
    load(scope, Access{memory_, [this, scope, request, response = std::move(response), complete = std::move(complete)]
        (const HarnessCredential *credential, Error error) mutable {
            if (request.has_account_request() && (credential || error.kind == Failure::UNAUTHENTICATED)) {
                account(response, credential);
                complete(std::move(response));
            } else if (!credential) {
                fail(complete, std::move(response), std::move(error));
            } else if (request.has_model_request()) {
                access(*credential, Access{memory_, [this, response = std::move(response), complete = std::move(complete)]
                    (const HarnessCredential *value, Error access_error) mutable {
                        if (value) models(*value, std::move(complete), std::move(response));
                        else fail(complete, std::move(response), std::move(access_error));
                    }});
            } else if (credential->provider_kind != HARNESS_CREDENTIAL_OAUTH_CODEX || !credentials_.update) {
                fail(complete, std::move(response),
                        failure(Failure::INVALID, "OAuth sign-in requires a ChatGPT provider profile."));
            } else if (request.has_login_start()) {
                login_start(scope, *credential, request.login_start().loopback_port(),
                               std::move(complete), std::move(response));
            } else {
                login_result(scope, *credential, request.login_result(), std::move(complete), std::move(response));
            }
        }});
}

void Provider::Impl::login_start(const Scope &scope, const HarnessCredential &credential,
                                    unsigned port, Reply reply, relmoor::wire::ControlReply response) {
    if (!port || port > 65535) {
        fail(reply, std::move(response), failure(Failure::INVALID, "A local OAuth callback port is required."));
        return;
    }
    const auto now = Clock::now();
    std::erase_if(attempts_, [now](const auto &attempt) { return attempt.oauth.deadline <= now; });
    auto entry = std::ranges::find_if(attempts_, [&](const auto &attempt) { return attempt.requested.owner == scope.owner; });
    const Scope resolved{scope.owner, id(credential.credential_id)};
    if (entry == attempts_.end() && attempts_.size() == max_owners) {
        fail(reply, std::move(response), provider_busy());
        return;
    }
    std::string_view client = credential.oauth_client;
    if (client.empty() && entry != attempts_.end() && entry->resolved == resolved &&
        entry->version == credential.credential_version) client = entry->oauth.client;
    char digits[5];
    const auto end = std::to_chars(digits, digits + sizeof(digits), port).ptr;
    std::pmr::string redirect("http://127.0.0.1:", &memory_);
    redirect.append(digits, end).append("/auth/callback");
    OAuthRequest oauth{random_value(memory_), random_value(memory_), random_value(memory_),
        std::move(redirect), std::pmr::string(client, &memory_), now + 10min};
    const auto challenge = pkce_challenge(oauth.verifier, memory_);
    const auto host = oauth_host(resolved, memory_);
    if (oauth.state.empty() || oauth.nonce.empty() || oauth.verifier.empty() || challenge.empty() || host.empty()) {
        fail(reply, std::move(response), failure(Failure::INTERNAL, "Could not prepare ChatGPT sign-in."));
        return;
    }
    std::pmr::string url(endpoints_.authorize, &memory_);
    url.append("?").append(form({
        {"client_id", oauth.client.empty() ? registration : std::string_view(oauth.client)},
        {"ext_agent_host_id", host}, {"response_type", "code"}, {"redirect_uri", oauth.redirect},
        {"scope", scopes}, {"resource", resource}, {"state", oauth.state}, {"nonce", oauth.nonce},
        {"code_challenge_method", "S256"}, {"code_challenge", challenge}
    }, memory_));
    if (oauth.client.empty()) url.append("&").append(form({{"agent_name_hint", "RELMOOR"}}, memory_));
    else if (credential.id_token[0] && !usable_scopes(credential.scope)) url.append("&").append(form({{"prompt", "consent"}}, memory_));
    Attempt next{scope, resolved, credential.credential_version, std::move(oauth)};
    if (entry == attempts_.end()) attempts_.push_back(std::move(next));
    else *entry = std::move(next);
    response.mutable_login_challenge()->set_authorization_url(url.data(), url.size());
    reply(std::move(response));
}

void Provider::Impl::login_result(const Scope &scope, const HarnessCredential &credential,
                                     const relmoor::wire::LoginResult &result, Reply reply, relmoor::wire::ControlReply response) {
    auto entry = std::ranges::find_if(attempts_, [&](const auto &attempt) {
        return attempt.requested == scope && !attempt.oauth.state.empty() && attempt.oauth.deadline > Clock::now() &&
            equal_secret(attempt.oauth.state, result.state());
    });
    if (entry == attempts_.end()) {
        fail(reply, std::move(response),
                failure(Failure::UNAUTHENTICATED, "The ChatGPT sign-in attempt could not be verified."));
        return;
    }
    auto current = std::move(*entry);
    attempts_.erase(entry);
    auto &oauth = current.oauth;
    if (current.resolved.credential_id != id(credential.credential_id) ||
        current.version != credential.credential_version) {
        fail(reply, std::move(response), credential_failure(HARNESS_CREDENTIAL_STALE));
        return;
    }
    if (result.has_error()) {
        fail(reply, std::move(response), result.error() == "access_denied"
            ? failure(Failure::FORBIDDEN, "ChatGPT consent was denied.")
            : failure(Failure::UNAUTHENTICATED, "ChatGPT sign-in did not complete."));
        return;
    }
    if (!result.has_code() || !opaque(result.code(), 8192) ||
        (oauth.client.empty() ? !client_id(result.issued_client_id())
                              : (!result.issued_client_id().empty() && std::string_view(result.issued_client_id()) != oauth.client))) {
        fail(reply, std::move(response),
                failure(Failure::UNAUTHENTICATED, "The OAuth callback did not match this registration."));
        return;
    }
    if (oauth.client.empty()) oauth.client = result.issued_client_id();
    auto payload = form({{"grant_type", "authorization_code"}, {"client_id", oauth.client},
                         {"code", result.code()}, {"code_verifier", oauth.verifier},
                         {"redirect_uri", oauth.redirect}, {"resource", resource}}, memory_);
    OPENSSL_cleanse(oauth.verifier.data(), oauth.verifier.size());
    oauth.verifier.clear();
    const auto started = start(endpoints_.token, std::move(payload), {}, "Content-Type: application/x-www-form-urlencoded",
                               0, max_control_response, HttpMode::oauth);
    if (!started) {
        fail(reply, std::move(response), provider_busy());
        return;
    }
    active_.at(*started).done = Transfer::Done{memory_,
        [this, current = std::move(current), candidate = copy_credential(credential, memory_),
         reply = std::move(reply), response = std::move(response)](Transfer &request, CURLcode status) mutable {
            if (status == CURLE_OK && request.status == 400 && read_api_error(json_pool_, request.body) == "invalid_grant") {
                // A dynamic registration can outlive its first (used or
                // expired) authorization code, but not a profile CAS change.
                current.oauth.state.clear();
                current.oauth.deadline = Clock::now() + 10min;
                if (attempts_.size() < max_owners) attempts_.push_back(std::move(current));
                fail(reply, std::move(response),
                        failure(Failure::UNAUTHENTICATED, "The authorization code expired. Start a fresh sign-in."));
            } else if (auto error = transport_failure(request, status, json_pool_)) {
                fail(reply, std::move(response), std::move(*error));
            } else {
                store_field(candidate->scope, {});
                if (!decode_token_response(json_pool_.read(request.body, max_control_response), *candidate, false)) {
                    fail(reply, std::move(response),
                            failure(Failure::PROVIDER, "ChatGPT returned an invalid OAuth token grant."));
                    return;
                }
                verify_login(std::move(current), std::move(candidate), std::move(reply), std::move(response));
            }
        }};
}

void Provider::Impl::verify_login(Attempt current, OwnedCredential candidate,
                                     Reply reply, relmoor::wire::ControlReply response) {
    const auto started = start(endpoints_.jwks, std::pmr::string(&memory_), {}, nullptr, 0, max_control_response, HttpMode::oauth);
    if (!started) {
        fail(reply, std::move(response), provider_busy());
        return;
    }
    active_.at(*started).done = Transfer::Done{memory_, [this, current = std::move(current), candidate = std::move(candidate),
        reply = std::move(reply), response = std::move(response)](Transfer &request, CURLcode status) mutable {
            if (auto error = transport_failure(request, status, json_pool_)) {
                fail(reply, std::move(response), std::move(*error));
                return;
            }
            const auto &oauth = current.oauth;
            auto identity = verify_identity(json_pool_, candidate->id_token, request.body, oauth.client, oauth.nonce, memory_);
            if (!identity || (candidate->subject[0] && identity->subject != candidate->subject) ||
                (candidate->oauth_client[0] && oauth.client != candidate->oauth_client) ||
                !store_field(candidate->subject, identity->subject) || !store_field(candidate->email, identity->email) ||
                !store_field(candidate->oauth_client, oauth.client)) {
                fail(reply, std::move(response),
                        failure(Failure::UNAUTHENTICATED, "The ChatGPT account identity could not be verified."));
                return;
            }
            update(std::move(candidate), Access{memory_, [reply = std::move(reply), response = std::move(response)]
                (const HarnessCredential *value, Error error) mutable {
                    if (!value) fail(reply, std::move(response), std::move(error));
                    else {
                        account(response, value);
                        reply(std::move(response));
                    }
                }});
        }};
}

void Provider::Impl::models(const HarnessCredential &credential, Reply reply, relmoor::wire::ControlReply response) {
    const bool compatible = credential.provider_kind == HARNESS_CREDENTIAL_OPENAI_COMPATIBLE;
    const auto custom_url = compatible ? provider_url(credential.base_url, "/models", memory_) : std::pmr::string(&memory_);
    const auto &url = compatible ? custom_url : endpoints_.models;
    const auto started = url.empty() ? std::expected<CURL *, TransferStartError>(std::unexpected(TransferStartError::configuration))
        : start(url, std::pmr::string(&memory_), compatible ? credential.bearer : credential.access_token, nullptr, 0, max_catalog_response,
                HttpMode::api, credential.ca_pem, compatible ? "https" : endpoints_.protocol);
    if (!started) {
        fail(reply, std::move(response), provider_busy());
        return;
    }
    active_.at(*started).done = Transfer::Done{memory_, [this, compatible, reply = std::move(reply), response = std::move(response)]
        (Transfer &request, CURLcode status) mutable {
            if (auto error = transport_failure(request, status, json_pool_)) {
                fail(reply, std::move(response), std::move(*error));
                return;
            }
            const auto catalog = json_pool_.read(request.body, max_catalog_response);
            const auto entries = json::member(catalog, compatible ? "data" : "models");
            if (!entries.is_array()) {
                fail(reply, std::move(response), failure(Failure::PROVIDER, "Provider returned an invalid model catalog."));
                return;
            }
            auto *list = response.mutable_model_list();
            for (const auto item : json::Array{entries}) {
                if (static_cast<unsigned>(list->models_size()) == max_models) break;
                if (!compatible && json::text(item, "visibility") != "list") continue;
                const auto slug = json::text(item, compatible ? "id" : "slug");
                auto name = json::text(item, "display_name");
                if (compatible && name.empty()) name = slug;
                if (!projection::valid_model(slug) || !displayable(name, 128)) {
                    fail(reply, std::move(response),
                            failure(Failure::PROVIDER, "Provider returned an invalid model catalog entry."));
                    return;
                }
                auto *model = list->add_models();
                model->set_slug(slug.data(), slug.size());
                model->set_display_name(name.data(), name.size());
            }
            reply(std::move(response));
        }};
}
} // namespace harness
