#pragma once

#include <stdbool.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

struct HarnessRuntime;
struct HarnessWorkerOptions {
    const char *bind_address, *tls_cert, *tls_key;
    int port;
    bool io, database;
    int worker_index, db_workers, quic_idle_timeout_ms;
};

struct HarnessRuntime *harness_worker_create(const struct HarnessWorkerOptions *, char *, size_t);
void harness_worker_destroy(struct HarnessRuntime *, char *, size_t);
int harness_worker_event_fd(const struct HarnessRuntime *);
int harness_worker_step(struct HarnessRuntime *, bool *listening, long *wait_ms, char *, size_t);

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
struct HarnessWorkerMemory {
    size_t db_watch_retained;
    size_t db_replay_live, db_replay_peak;
    size_t io_peer_retained, io_provider_retained, io_quic_retained;
};
void harness_worker_memory(const struct HarnessRuntime *, struct HarnessWorkerMemory *);
#endif

#ifdef __cplusplus
}
#endif
