# Security

## Report a vulnerability

Use [GitHub private vulnerability reporting](https://github.com/Ryan-Kilgore/relmoor/security/advisories/new)
if available. Otherwise, ask the maintainer for a private channel without
posting sensitive details. Include the affected version, worker
layout, expected behavior, and a minimal reproduction with synthetic data.

Remove pairing keys, authorization URLs, tokens, raw provider traffic,
workspace content, and database dumps from reports and public logs.

## Local deployment

The example profile listens on loopback and uses a private Unix socket
with local trust authentication for PostgreSQL administration. Processes
running as the profile owner can administer that database. Use a dedicated
account and keep the profile, backups, and client journal private.

- Keep the CA signing key and server TLS key in the server profile. Give a
  client the CA certificate and its own pairing key. Register only the
  public pairing key in the binding.
- Treat the credential catalog, database backups, and WAL as sensitive.
  Provider profiles can contain bearer and OAuth tokens. Bind credential
  values through an administrative connection and review logging settings
  before adding them.
- Grant only the roles and workspace that each peer needs. Use separate
  observer keys for signed tool evidence. A client-only binding cannot run
  tools on its own.
- Set tool policy at the runner. Review the working directory, command,
  and expected effects before authorizing execution. Retain the journal for
  [reconciliation after interruption](docs/durability.md#runner-recovery).

See [local setup](application/README.md), [identity management](extension/sql/app/20-identity.sql),
and [pairing rules](proto/HARNESS-LANES.md#pairing-and-instances).
