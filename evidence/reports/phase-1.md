# Phase 1 — executable Lean oracle receipt

Trusted oracle freeze commit: `d33893d56b71ad9334f05d7ac47f28bce0a3611a`. SHA-256 of [`oracle-lean.sha256`](../manifests/oracle-lean.sha256): `a0f617a3eac6f6e82bb1f22196206fc5f5c29c9bd86f2bd5030f5a51c9a51ea0`.

## Execution

At the repository root, using checkout-local `just` 1.59.0 and Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`):

```sh
just setup-core3
just audit FenceTags Retention Mailbox MailboxDurable RemoteDelegation PublicEvidence SplitWinnerRefinement CompositionalCert
bash oracle/lean/oracle.sh build
python3 -I -B oracle/lean/check.py
```

All exited 0. Setup verified the Mathlib and inherited package revisions in [`lake-manifest.json`](../../toolchain/core3/lake-manifest.json) and reused 590 cached files. The selected source closure emitted `PASS: 40 fresh modules; transitive axiom audit`, 3,750 summed audited declarations and zero warnings. The fresh oracle build emitted `PASS: 45 Lean modules built for oracle` (40 frozen modules and five adapter modules, adapter warnings promoted to errors).

The [executable witnesses](../../oracle/lean/check.py) used one persistent JSONL process and received exactly the following pass lines:

```text
PASS: check_fence
PASS: check_retention
PASS: check_mailboxes
PASS: check_public_cut
PASS: check_in_flight
PASS: check_split
PASS: check_composition
```

They checked withheld, stale and spent tags across wrap; unknown after eviction (not freshness); admissible mailbox operations and permission without readiness; durable mailbox crash and rejection of a changed-store crash; rejection of crossed observation/state pairs; opposite effects under the same local public trace and definite stop only with the exposed join; independent recipient fence/idempotency controls; recipient-owned pending work surviving local crash and blocking an early join; first application versus a deduplicated winner with stranded and explicitly refunded credit; and addressed supply with rejected deferral-as-supply and incomplete safety certificates. The oracle uses source-backed rows and fixed-command projection/terminal queries, not a certification of arbitrary controllers or of PostgreSQL runtime behavior. See the [protocol and scope](../../oracle/lean/README.md).

## Freeze and trusted pins

`git diff --exit-code 69f3867a73cd33c4ae113f80f976176a79d88bf7 -- reference/core3-v1 evidence/manifests/core3-v1.sha256 scripts/gates/verify-core3.sh scripts/core3-toolchain.sh scripts/setup-core3-toolchain.sh toolchain/core3 CONTRACT.md` exited 0. Comparing the registered gate to the same anchor with only the new registry tuple normalized back to the bootstrap literal returned zero diff; no check or prior entry changed. `just freeze` executed `scripts/gates/check-freeze.sh` and exited 0 with `PASS: core3-v1 (102 files)` and `PASS: lean (8 files)`.

After committing the validated adapter and registration, `git diff --exit-code d33893d56b71ad9334f05d7ac47f28bce0a3611a -- oracle/lean evidence/manifests/oracle-lean.sha256 scripts/gates/check-freeze.sh` exited 0 and `sha256sum --strict --check` confirmed the manifest digest above.
