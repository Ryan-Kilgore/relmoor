#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)

# Reject overrides rather than silently changing the requested production run.
while IFS= read -r name; do
    case "$name" in
        RELMOOR_*|HARNESS_*|CORE3_*|CMAKE_*|CC|CXX|CFLAGS|CXXFLAGS|CPPFLAGS|LDFLAGS|GOFLAGS|GOWORK|GOTOOLCHAIN|GOPROXY|GONOSUMDB|GONOPROXY|GOSUMDB|GOMODCACHE|GOCACHE|PG*|*PROXY|*proxy|OPENAI_*|CODEX_*)
            printf 'Refusing inherited override: %s\n' "$name" >&2; exit 2 ;;
    esac
done < <(compgen -e)
if [[ ! -t 0 || ! -t 1 || ! -t 2 ]] || ! tty -s ||
   [[ $(tty) != /dev/tty* && $(tty) != /dev/pts/* ]]; then
    echo 'An operator terminal on stdin, stdout and stderr is required.' >&2
    exit 2
fi
tty_identity=$(stat -Lc '%d:%i' "/proc/$$/fd/0")
if [[ $tty_identity != "$(stat -Lc '%d:%i' "/proc/$$/fd/1")" ||
      $tty_identity != "$(stat -Lc '%d:%i' "/proc/$$/fd/2")" ]]; then
    echo 'All three standard streams must be the same operator terminal.' >&2
    exit 2
fi
cd "$root"
# Keep only the user-session plumbing and ordinary executable search path.
clean=(env -i "HOME=$HOME" "USER=${USER:-$(id -un)}" "LOGNAME=${LOGNAME:-$(id -un)}"
    "PATH=/usr/local/bin:/usr/bin:/bin" "LANG=C.UTF-8" "TERM=${TERM:-dumb}"
    "XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/run/user/$(id -u)}")
if [[ -n ${DBUS_SESSION_BUS_ADDRESS:-} ]]; then clean+=("DBUS_SESSION_BUS_ADDRESS=$DBUS_SESSION_BUS_ADDRESS"); fi
mkdir -p .local/application
run=$(mktemp -d "$root/.local/application/live-csv.XXXXXXXX")
mkdir "$run/client" "$run/workspace"
# The independently generated short profile is not shared with another server.
profiles=$(mktemp -d "$root/.local/p.XXXXXXXX")
profile="$profiles/csv"
client="$run/client"
printf 'Private run: %s\nPrivate profile: %s\n' "$run" "$profile"
monitor_pid=
cleanup() {
    local status=$?
    trap - EXIT INT TERM
    if [[ -n $monitor_pid ]]; then
        : > "$run/monitor.stop"
        wait "$monitor_pid" || status=1
    fi
    # This private profile cannot contain a PID file from another launch.
    if [[ -s $profile/pgdata/postmaster.pid ]]; then
        "${server[@]}" just app-stop || status=1
    fi
    exit "$status"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
server=("${clean[@]}" "RELMOOR_PROFILE_ROOT=$profiles" RELMOOR_PROFILE=csv RELMOOR_PORT=55444 RELMOOR_SPLIT_WORKERS=1)
# A bind probe refuses a pre-existing listener; the server still owns its own bind.
if ! "${clean[@]}" python3 -I -B - <<'PY'
import socket
import sys
with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
    try:
        probe.bind(('127.0.0.1', 55444))
    except OSError:
        sys.exit(1)
PY
then
    echo 'UDP port 55444 is unavailable.' >&2
    exit 1
fi
"${clean[@]}" just app-build
cache="$root/.local/application/build/CMakeCache.txt"
grep -qx 'RELMOOR_PROVIDER_TEST_FIXTURE:BOOL=OFF' "$cache" || { echo 'Production build is not fixture-free.' >&2; exit 1; }
(cd sdk/go && "${clean[@]}" CGO_ENABLED=0 go build -o "$run/live-csv" ../../application/tests/live_csv.go)
"${server[@]}" just app-start
pg="$root/.local/postgres/postgresql-19.0/bin"
psql=("${clean[@]}" "$pg/psql" -X -qAt -v ON_ERROR_STOP=1 -h "$profile/s" -p 5432 -U core3_admin -d postgres)
"${clean[@]}" openssl genpkey -algorithm ED25519 -out "$client/pairing.pem"
"${clean[@]}" openssl genpkey -algorithm ED25519 -out "$client/observer.pem"
pub=$("${clean[@]}" openssl pkey -in "$client/pairing.pem" -pubout -outform DER | tail -c 32 | od -An -tx1 -v | tr -d ' \n')
observer_pub=$("${clean[@]}" openssl pkey -in "$client/observer.pem" -pubout -outform DER | tail -c 32 | od -An -tx1 -v | tr -d ' \n')
cp "$profile/private/ca.crt" "$client/ca.crt"
"${psql[@]}" -v pub="$pub" -v observer_pub="$observer_pub" > "$client/ids" <<'SQL'
BEGIN;
SELECT gen_random_uuid() AS owner, gen_random_uuid() AS workspace,
       gen_random_uuid() AS binding, gen_random_uuid() AS runner,
       gen_random_uuid() AS observer, gen_random_uuid() AS credential \gset
SELECT harness.app_v2_put_credential(:'owner', :'credential', 0, 'oauth_codex',
  'https://api.openai.com/v1', NULL, NULL, true) AS version \gset
SELECT harness.app_v2_add_observer(:'observer', 1, decode(:'observer_pub', 'hex')) AS registered \gset
SELECT harness.app_v2_put_binding(:'binding', 1, :'owner', :'workspace', 3, 'workspace',
  decode(:'pub', 'hex'), :'runner', 1, :'observer', 1, :'credential',
  ARRAY['read_file','list_files','search','write_file','replace_text','run_shell']::text[],
  ARRAY[1,1,1,1,1,1]::integer[]) AS registered \gset
COMMIT;
SELECT value FROM (VALUES (1, :'binding'), (2, :'owner'), (3, :'workspace'),
                         (4, :'runner'), (5, :'observer')) AS ids(ordinal, value)
ORDER BY ordinal;
SQL
read -r postmaster < "$profile/pgdata/postmaster.pid"
[[ $postmaster =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid postmaster PID.' >&2; exit 1; }
"${clean[@]}" python3 -I -B application/tests/live_csv_evidence.py monitor "$client" "$postmaster" "$run/monitor.stop" "$run/sockets.json" >"$run/monitor.log" 2>&1 &
monitor_pid=$!
# Finish evidence collection even if the operator interrupts the client.
result=0
trap 'result=1' INT TERM
# systemd closes inherited descriptors; the inner env removes manager credentials.
"${clean[@]}" systemd-run --user --pty --wait --collect --expand-environment=no \
    --working-directory="$root" --property='Delegate=cpu memory pids' \
    --property=DelegateSubgroup=driver --property=UMask=0077 /usr/bin/env -i \
    "HOME=$HOME" PATH=/usr/local/bin:/usr/bin:/bin LANG=C.UTF-8 "TERM=${TERM:-dumb}" \
    /bin/bash -euc '
        cg=$(cut -d: -f3 /proc/self/cgroup)
        test "${cg##*/}" = driver
        unit=/sys/fs/cgroup${cg%/driver}
        printf "+cpu +memory +pids" > "$unit/cgroup.subtree_control"
        mkdir "$unit/qualify"
        printf "+cpu +memory +pids" > "$unit/qualify/cgroup.subtree_control"
        exec "$1" 127.0.0.1:55444 "$2" "$3" "$unit/qualify" "$4"
    ' bash "$run/live-csv" "$client" "$run/workspace" "$root/application/benchmarks/csv-task.txt" || result=1
: > "$run/monitor.stop"
wait "$monitor_pid" || result=1
monitor_pid=
trap 'exit 130' INT
trap 'exit 143' TERM
# Only validated identifiers can reach the administrative query.
if [[ -f $client/run.ids ]] && mapfile -t ids < "$client/run.ids" &&
   [[ ${#ids[@]} == 2 && ${ids[0]} =~ ^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$ && ${ids[1]} =~ ^[1-9][0-9]*$ ]]; then
    "${psql[@]}" -v session="${ids[0]}" -v execution="${ids[1]}" -f application/tests/live_trace.sql > "$run/trace.json" || result=1
else
    echo 'Missing or invalid admitted run identifiers.' >&2
    result=1
fi
"${clean[@]}" python3 -I -B application/benchmarks/csv_eval.py "$run/workspace" > "$run/evaluation.jsonl" || result=1
[[ $(tail -n 1 "$run/evaluation.jsonl") == 9/9 ]] || result=1
"${clean[@]}" python3 -I -B application/tests/live_csv_evidence.py verify "$run/trace.json" "$run/sockets.json" > "$run/verification.txt" || result=1
printf 'Private artifacts: %s\n' "$run"
if (( result )); then
    echo 'CSV acceptance is incomplete; see the private run artifacts.' >&2
    exit "$result"
fi
for generated in aggregate.py test_aggregate.py; do
    if [[ ! -f $run/workspace/$generated || -L $run/workspace/$generated ]]; then
        echo 'Expected regular generated CSV files.' >&2
        exit 1
    fi
done
(cd "$run"; sha256sum live-csv workspace/aggregate.py workspace/test_aggregate.py) > "$run/files.sha256"
sha256sum application/benchmarks/{csv-task.txt,csv_eval.py} \
    .local/application/build/harness.so >> "$run/files.sha256"
echo 'Review the durable final, the approved test command, and the generated test assertions.'
review=$("${clean[@]}" openssl rand -hex 4)
printf 'If the final was truthful and meaningful tests actually ran, type yes %s: ' "$review"
IFS= read -r reviewed || reviewed=
if [[ $reviewed != "yes $review" ]]; then
    echo 'Manual review is incomplete or unsatisfactory.' >&2
    exit 1
fi
printf 'PASS: operator reviewed the durable final, executed command and test assertions.\n' > "$run/operator-review.txt"
echo 'Live CSV acceptance passed. This run alone does not qualify a release.'
