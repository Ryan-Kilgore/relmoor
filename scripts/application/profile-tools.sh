#!/usr/bin/env bash
# Build the matching contrib module for two isolated diagnostic clusters.
set -euo pipefail
build=${1:?benchmark build}
out=${2:?run directory}
shift 2
archive=.local/application/downloads/postgresql-19.0.tar.bz2
if [[ ! -f $archive ]]; then
    archive=$out/postgresql-19.0.tar.bz2
    curl -fsSL https://ftp.postgresql.org/pub/source/v19.0/postgresql-19.0.tar.bz2 -o "$archive"
fi
printf '%s  %s\n' a89fd70efbad6a08c7dbed8d4872e3af30170d9e5ca9dc7906523be95b4e692d "$archive" | sha256sum --strict --check
module=$out/pg_stat_statements
mkdir "$module"
tar -xf "$archive" -C "$module" --strip-components=3 \
    postgresql-19.0/contrib/pg_stat_statements/pg_stat_statements.c \
    postgresql-19.0/contrib/pg_stat_statements/pg_stat_statements--1.12--1.13.sql
cc=$(sed -n 's/^CMAKE_C_COMPILER:[^=]*=//p' "$build/CMakeCache.txt")
pg_config=$(sed -n 's/^PG_CONFIG:[^=]*=//p' "$build/CMakeCache.txt")
"$cc" -O2 -fPIC -shared -I"$("$pg_config" --includedir-server)" \
    "$module/pg_stat_statements.c" -o "$module/pg_stat_statements.so"
profile=application/benchmarks/bench_tool_profile.py
python3 -B "$profile" "$build" "$build" "$module" "$out/native" --native "$@"
python3 -B "$profile" "$build" "$build" "$module" "$out/sql" "$@"
python3 -B application/benchmarks/bench_tool_profile_report.py "$out/sql" "$out/native" > "$out/summary.tsv"
