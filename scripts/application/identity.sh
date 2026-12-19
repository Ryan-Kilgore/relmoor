#!/usr/bin/env bash
set -euo pipefail
umask 077
if [[ $# != 1 ]]; then
    echo 'usage: identity.sh PRIVATE_DIRECTORY' >&2
    exit 2
fi
private=$1
mkdir -p "$private"
exec 9>"$private/identity.lock"
flock 9
if [[ ! -f $private/pairing.key ]]; then
    head -c 32 /dev/urandom > "$private/pairing.key"
fi
if [[ -f $private/tls.crt && -f $private/tls.key && -f $private/ca.crt ]]; then
    exit 0
fi
command -v certtool >/dev/null || { echo 'Install GnuTLS certtool or provision TLS PEM files.' >&2; exit 1; }
working=$(mktemp -d -- "$private/identity.XXXXXXXX")
trap 'rm -f -- "$working"/{ca.conf,ca.crt,ca.key,tls.conf,tls.crt,tls.key}; rmdir -- "$working"' EXIT
cat > "$working/ca.conf" <<'CA'
cn = RELMOOR local transport CA
expiration_days = 365
ca
cert_signing_key
CA
cat > "$working/tls.conf" <<'TLS'
cn = localhost
expiration_days = 365
dns_name = localhost
ip_address = 127.0.0.1
ip_address = ::1
tls_www_server
signing_key
TLS
if ! {
    certtool --generate-privkey --key-type ecdsa --curve secp256r1 --outfile "$working/ca.key" &&
    certtool --generate-self-signed --load-privkey "$working/ca.key" --template "$working/ca.conf" --outfile "$working/ca.crt" &&
    certtool --generate-privkey --key-type ecdsa --curve secp256r1 --outfile "$working/tls.key" &&
    certtool --generate-certificate --load-privkey "$working/tls.key" --load-ca-privkey "$working/ca.key" \
        --load-ca-certificate "$working/ca.crt" --template "$working/tls.conf" --outfile "$working/tls.crt" &&
    mv -- "$working"/{tls.crt,tls.key,ca.crt} "$private/"
} > "$private/certtool.log" 2>&1; then
    printf 'Local TLS provisioning failed; see %s/certtool.log\n' "$private" >&2
    exit 1
fi
