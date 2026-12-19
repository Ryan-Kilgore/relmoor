#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
pg=${HARNESS_PG_BIN:-$root/.local/postgres/postgresql-19.0/bin}
action=${1:-}
profile=${RELMOOR_PROFILE:-default}
port=${RELMOOR_PORT:-55443}
address=${RELMOOR_BIND_ADDRESS:-127.0.0.1}
split=${RELMOOR_SPLIT_WORKERS:-}
state=${RELMOOR_PROFILE_ROOT:-$root/.local/application/profiles}/$profile
build=${RELMOOR_BUILD_DIR:-$root/.local/application/build}
if [[ ! $profile =~ ^[a-zA-Z0-9_-]{1,32}$ \
   || ! $port =~ ^[0-9]{1,5}$ ]] \
   || (( 10#$port < 1 || 10#$port > 65535 )); then
    echo 'Invalid RELMOOR profile or port' >&2
    exit 2
fi
if [[ -n $split && $split != 0 && $split != 1 ]]; then
    echo 'RELMOOR_SPLIT_WORKERS must be 0 or 1.' >&2
    exit 2
fi
port=$((10#$port))
if [[ ! -x $pg/pg_ctl ]]; then
    echo 'Run just setup-postgres first.' >&2
    exit 1
fi
private=$state/private
stage=$state/install
sock=$state/s
# This socket is installation/maintenance only. The runtime client never gets it.
ctl() { "$pg/pg_ctl" -D "$state/pgdata" "$@"; }
admin() { env -u PGHOSTADDR -u PGSERVICE "$pg/psql" -X -v ON_ERROR_STOP=1 -h "$sock" -p 5432 -U core3_admin -d postgres "$@"; }
quote() {
    local text=${1//\\/\\\\}
    text=${text//\'/\'\'}
    printf "'%s'" "$text"
}
start() {
    if ctl status >/dev/null 2>&1; then
        if [[ $action == ensure ]]; then return; fi
        echo "RELMOOR profile $profile is already running; use restart to change its settings." >&2
        exit 1
    fi
    if [[ ! -f $build/harness.so || ! -f $build/harness.control ]]; then
        echo 'Build the application with just app-build first.' >&2
        exit 1
    fi
    mkdir -p "$private" "$sock" "$stage"
    "$root/scripts/application/identity.sh" "$private"
    if [[ ! -f $state/pgdata/PG_VERSION ]]; then
        "$pg/initdb" -D "$state/pgdata" -U core3_admin --auth-local=trust --auth-host=reject --encoding=UTF8 --no-locale
    fi
    DESTDIR=$stage cmake --install "$build"
    library=$stage$("$pg/pg_config" --pkglibdir)
    share=$stage$("$pg/pg_config" --sharedir)
    cat > "$state/application.conf" <<CONF
listen_addresses = ''
unix_socket_directories = $(quote "$sock")
unix_socket_permissions = 0700
extension_control_path = $(quote "$share")
dynamic_library_path = $(quote "$library:\$libdir")
shared_preload_libraries = 'harness'
harness.enabled = on
${split:+harness.split_workers = $split}
harness.bind_address = $(quote "$address")
harness.port = $port
harness.tls_cert = $(quote "$private/tls.crt")
harness.tls_key = $(quote "$private/tls.key")
CONF
    # pg_ctl passes -o via a shell, so quote the single server option for it.
    printf -v option '%q' "config_file=$state/application.conf"
    ctl -l "$state/postgres.log" -o "-c $option" -w start
    if ! admin -q <<'SQL'; then
DO $$
DECLARE installed text;
        target text;
BEGIN
    SELECT extversion INTO installed FROM pg_catalog.pg_extension WHERE extname = 'harness';
    SELECT default_version INTO STRICT target FROM pg_catalog.pg_available_extensions WHERE name = 'harness';
    CASE
        WHEN installed IS NULL THEN CREATE EXTENSION harness;
        WHEN installed = target THEN
            IF pg_catalog.to_regclass('harness.app_v2_session') IS NULL THEN
                RAISE EXCEPTION 'profile contains a different harness % catalog; use a fresh RELMOOR profile', target;
            END IF;
        WHEN EXISTS (
            SELECT FROM pg_catalog.pg_extension_update_paths('harness') AS upgrade(from_version, to_version, route)
            WHERE upgrade.from_version = installed AND upgrade.to_version = target
                AND upgrade.route IS NOT NULL
        ) THEN EXECUTE format('ALTER EXTENSION harness UPDATE TO %L', target);
        ELSE RAISE EXCEPTION 'profile has no harness upgrade path from % to %; no migration was run', installed, target;
    END CASE;
    IF (SELECT extversion FROM pg_catalog.pg_extension WHERE extname = 'harness') IS DISTINCT FROM target THEN
        RAISE EXCEPTION 'RELMOOR requires the % application package', target;
    END IF;
END
$$;
SQL
        ctl -m fast -w stop
        exit 1
    fi
    printf 'RELMOOR profile %s is starting on UDP %s:%s. Log: %s\n' "$profile" "$address" "$port" "$state/postgres.log"
}
case "$action" in
    start|ensure) start ;;
    status) ctl status ;;
    stop) ctl -m fast -w stop ;;
    restart) ctl -m fast -w stop; start ;;
    *) echo 'usage: cluster.sh start|ensure|stop|status|restart' >&2; exit 2 ;;
esac
