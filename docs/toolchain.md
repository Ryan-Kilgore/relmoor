# Host prerequisites

Use Linux x86-64 and an unprivileged account. The server and its tests need a
kernel that permits `io_uring`. Some container profiles block those system
calls. Keep enough free disk space for the pinned Lean imports and multiple
PostgreSQL builds if you plan to run server qualification.

## Build and local launch

Run as an unprivileged user on Linux x86-64 with `io_uring` permitted
and loopback UDP available. Install these tools with your host package manager.

| Purpose | Packages or commands |
| --- | --- |
| Source and scripts | Git, Bash, `just` 1.40 or newer, Python 3.11 or newer, GNU coreutils, util-linux (`flock`), tar, gzip, bzip2, xz, and curl |
| C and C++ builds | Clang and Clang++ with C++23 support (the scripts prefer Clang 22), libstdc++ development headers, Make, CMake, Ninja, pkg-config, and GNU binutils |
| PostgreSQL build | M4, Bison, Flex, and Perl |
| Provider HTTPS | Shared OpenSSL 3 and its development headers, plus OpenSSL-backed shared libcurl with HTTPS, HTTP/2, and asynchronous DNS |
| Local TLS and pairing keys | GnuTLS `certtool` and the OpenSSL 3 CLI (`/usr/bin/openssl`), both needed for the demo's disposable keys |
| Demo and Go examples | Go 1.26 |

`just demo` builds the server fixture and Go example automatically. It
doesn't need the formal tools or sanitizer builds. Allow first-run downloads
from PostgreSQL and GitHub and access to Go modules. PostgreSQL and native
builds use `.local/`; Go uses its configured module and build caches.

`just app-build` provisions the pinned PostgreSQL 19.0 and native dependency
kits. It builds the extension and the C++ SDK under `.local/application/build/`.
Set `HARNESS_CC` and `HARNESS_CXX` if the required Clang drivers have
different names.

## Server qualification

In addition to the build tools, install Java, Zstandard, ripgrep and
`psycopg2` for the system Python. The sanitizer builds need the matching Clang
compiler-rt and LLVM symbolizer. See the
[sanitizer build script](../extension/tools/sanitize.sh) for runtime selection.

Run `just setup` to provision Lean and its pinned Mathlib imports, Alloy and
TLC, the PostgreSQL SSL and `io_uring` kit, the HTTP/2 test wheels, and the
instrumented PostgreSQL kits. The downloads also use the Mathlib cache and
PyPI's file host. `just setup-core3` and `just setup-models` can provision
the formal tools separately. Verify with `just app-verify server`.

The separate Go SDK requires Go 1.26. See the
[Go SDK guide](../sdk/go/README.md) for checkout-local usage.
