#pragma once

#include <pthread.h>
#include <signal.h>

namespace harness {
// Restrict native helper threads to I/O. The owner restores its PostgreSQL
// signal handling immediately after the call that can start those threads.
class WorkerSignalBlock {
public:
    WorkerSignalBlock() noexcept : error_(pthread_sigmask(SIG_BLOCK, &signals(), &saved_)) {}
    ~WorkerSignalBlock() { if (!error_) pthread_sigmask(SIG_SETMASK, &saved_, nullptr); }
    WorkerSignalBlock(const WorkerSignalBlock &) = delete;
    WorkerSignalBlock &operator=(const WorkerSignalBlock &) = delete;
    bool active() const noexcept { return error_ == 0; }

private:
    static const sigset_t &signals() noexcept {
        static const auto mask = [] {
            sigset_t result;
            sigemptyset(&result);
            const int blocked[] = {SIGHUP, SIGINT, SIGQUIT, SIGTERM, SIGALRM, SIGUSR1, SIGUSR2, SIGPIPE};
            for (const auto signal : blocked) sigaddset(&result, signal);
            return result;
        }();
        return mask;
    }
    sigset_t saved_{};
    int error_;
};
} // namespace harness
