#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
exec systemd-run --user --wait --pipe --collect --expand-environment=no \
    --working-directory="$root/sdk/go" --property='Delegate=cpu memory pids' \
    --property=DelegateSubgroup=driver \
    --setenv="GOMODCACHE=$(go env GOMODCACHE)" --setenv="GOCACHE=$(go env GOCACHE)" \
    --setenv="GOPROXY=$(go env GOPROXY)" "$(command -v bash)" -euc '
        cg=$(cut -d: -f3 /proc/self/cgroup)
        test "${cg##*/}" = driver
        unit=/sys/fs/cgroup${cg%/driver}
        printf "+cpu +memory +pids" > "$unit/cgroup.subtree_control"
        mkdir "$unit/qualify"
        printf "+cpu +memory +pids" > "$unit/qualify/cgroup.subtree_control"
        RELMOOR_TEST_CGROUP="$unit/qualify" CGO_ENABLED=0 exec "$1" test -v ./workspace -run "^TestLinuxSandbox$" -count=1
    ' bash "$(command -v go)"
