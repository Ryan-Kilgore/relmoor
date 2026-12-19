#include <openssl/evp.h>
#include <relmoor/backend.hpp>
#include <relmoor/cursor.hpp>
#include <relmoor/runner.hpp>

#include <memory>
#include <utility>

#if __has_include("quic/session.hpp") || __has_include("quic/transport.hpp")
#error "SDK consumers should only inherit the public headers"
#endif

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> key{
        EVP_PKEY_Q_keygen(nullptr, nullptr, "ED25519"), EVP_PKEY_free};
    relmoor::Config config{.host = "127.0.0.1", .ca_file = argv[1], .port = 1,
        .binding = {1}, .binding_version = 1, .instance_id = {2}, .datagrams = false};
    relmoor::Backend backend(std::move(config), *key, nullptr);
    if (backend.event_fd() < 0 || backend.welcome()) return 1;


    relmoor::Cursor cursor;
    relmoor::wire::DurableEvent event;
    event.set_sequence(1);
    event.set_execution_id(1);
    event.mutable_user_text()->set_text("public consumer");
    relmoor::Notice notice = relmoor::events::Durable{{}, {}, 0, event};
    return cursor.accept(std::get<relmoor::events::Durable>(notice).durable) == relmoor::Cursor::Result::next ? 0 : 1;
}
