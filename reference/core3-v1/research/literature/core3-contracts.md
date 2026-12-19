# Core3 Phases 6–8 — contract sources

[Checked local contracts](../synthesis/core3-contracts.md). Prior inspection is distinguished from the 2026-11-22 retrievals below. No external proof artifact or implementation is a dependency.

## S104 — Leases and recovering outstanding rights

Cary G. Gray and David R. Cheriton, “Leases: An Efficient Fault-Tolerant Mechanism for Distributed File Cache Consistency,” SOSP 1989, pp. 202–210. [DOI](https://doi.org/10.1145/74850.74870) · [Proceedings scan](https://www.cs.cmu.edu/~15712/papers/gray89.pdf).

**Established (selected primary text, 2026-11-21):** [Rung 3's inspection](ladder-rung-3.md#gray-and-cheriton) located §§2 and 5 (pp. 202–203, 207–208), and the opening of §3.1 (p. 204). The server defers a write until outstanding holders assent or their leases expire; recovery can preserve rights by consulting persistent lease information or waiting out the maximum term under the source's timing assumptions. The 2026-11-22 retrieval returned the scan but no usable text extraction; the locators rely on the prior inspection. Phase 6 models replacement by a new generation, not expiry or a wall-clock lease.

## S105 — Monotone fencing at the effect boundary

Martin Kleppmann, “How to do distributed locking,” 8 February 2016, [author's article](https://martin.kleppmann.com/2016/02/08/how-to-do-distributed-locking.html#making-the-lock-safe-with-fencing). The “Protecting a resource with a lock” and “Making the lock safe with fencing” sections were inspected on 2026-11-22, also [located in Rung 6](ladder-rung-6.md#burrows-2006-and-kleppmann-2016-the-receiving-service-must-fence).

**Established (located design argument, not a general proof):** a separate pre-check does not cover a delay before the effect. A recipient that has already processed token 34 rejects delayed token 33. This is a highest-observed-token guard. The local model instead checks equality with the **authoritative current generation** at the effect boundary; it rejects an old holder immediately after replacement, even before the replacement holder acts. This stronger visibility and atomicity are model assumptions, not consequences of the article.

## S106 — Failed-call ambiguity

Andrew D. Birrell and Bruce Jay Nelson, “Implementing Remote Procedure Calls,” ACM TOCS 2(1), 39–59 (1984). [DOI](https://doi.org/10.1145/2080.357392) · [Journal scan](https://www.cs.cmu.edu/~dga/15-712/F07/papers/birrell842.pdf).

**Established (selected primary text, 2026-11-21):** [Rung 2's inspection](ladder-rung-2.md#rpc-and-delivery) located §§3.1–3.2, pp. 49–51. Normal return guarantees one invocation; at call failure there may have been zero or one. The renewed scan retrieval on 2026-11-22 yielded no usable extraction. The local impossibility is separately proved for a substantive non-idempotent effect and common timeout, assuming a compulsory definite report and no other evidence. The source's invocation guarantee is not an exactly-once result for arbitrary external effects.

## S107 — Safe retry is not evidence of success

Pat Helland, “Life beyond Distributed Transactions: an Apostate’s Opinion,” CIDR 2007, pp. 132–141, [conference edition](https://www.cidrdb.org/cidr2007/papers/cidr07p15.pdf). Inspected 2026-11-22: §5, pp. 138–140, especially “Defining Idempotence of Substantive Behavior,” “Remembering Messages as State,” and “Ensuring At-Most-Once Acceptance via Activities”; see also [Rung 2](ladder-rung-2.md#idempotence-and-completion-records).

**Established (located design discussion):** avoiding repeated substantive effects is distinct from reconstructing the same reply; remembered processing must survive where it is needed to suppress duplicates. The local durable bit is an assumed idempotent effect boundary for one identity. Neither idempotence nor a timeout entails successful completion. A finite explicit cutoff permits a truthful `unknown`, not guaranteed effect execution.

## S108 — Continuation indistinguishability

Anil Nerode, “Linear Automaton Transformations,” Proc. AMS 9(4), 541–544 (1958), [DOI](https://doi.org/10.1090/S0002-9939-1958-0135681-9). **Metadata only** on 2026-11-22 ([Crossref](https://api.crossref.org/works/10.1090/S0002-9939-1958-0135681-9)); proof locator unverified. John Myhill, *Finite Automata and the Representation of Events* (1957), [report lead](https://apps.dtic.mil/sti/pdfs/AD0137398.pdf): bibliographic lead only; text and proof locator unverified. [Historical retrieval limits](ladder-cleanup-0.md#retrieval-limits-and-provenance).

**Established comparison:** reuse [S40](minimal-automata.md#s40--finite-memory-up-to-identity-symmetry), published 2014 edition, Theorem 5.2 (nominal Myhill–Nerode) and §2, Example 2.5 (finite tuple orbits versus unbounded subsets), inspected 2026-11-03. The local argument is the elementary continuation-separation direction: distinct one-record histories must disagree on a subsequent common query. It checks its own Nat pigeonhole lemma; it does not depend on the historical proofs or claim a characterization of nominal or randomized machines.

## Phase 8 — split checks and tag wraparound

**Check-then-act (S105, re-inspected 2026-11-22).** The last-check-before-write argument is in “Protecting a resource with a lock”; the recipient-side monotone-token remedy is in “Making the lock safe with fencing.” The delay can fall after the last check and before the effect. The local split-step witness does not model elapsed time: a replacement between the two transitions suffices. [Redell, MAC TR-140, §3.5, pp. 111–113, Fig. 3.5-6](ladder-rung-6.md#redell-1974-selective-revocation-no-unsafe-reuse-and-the-checkuse-gap) supplies a previously inspected check/revoke/write example; its timing-independent observation criterion is weaker than forbidding an effect after the authoritative revocation step.

### S109 — Finite update tags and ABA

Maged M. Michael, “Hazard Pointers: Safe Memory Reclamation for Lock-Free Objects,” *IEEE Transactions on Parallel and Distributed Systems* 15(6), 491–504, June 2004. [DOI](https://doi.org/10.1109/TPDS.2004.8) · [Journal PDF](https://www.eecg.utoronto.ca/~amza/ece1747h/papers/hazard_pointers.pdf).

**Established (selected primary text, 2026-11-22):** §2.3, p. 493, describes the A→B→A comparison failure; §6.1.1, p. 502, describes update counters and explicitly requires ruling out full wraparound within a single attempt. Inspected the passages in the journal PDF extraction. The local lower bound compares two simultaneously admissible holder slots and gives the exact `H+D` threshold for a one-sided age decoder; neither hazard-pointer correctness nor a claim of priority for that threshold is imported.

### S110 — Serial-number arithmetic

R. Elz and R. Bush, *Serial Number Arithmetic*, RFC 1982, August 1996, [RFC Editor edition](https://www.rfc-editor.org/rfc/rfc1982). **Established (specification, inspected 2026-11-22):** §§2–3.2 prescribe modular increment and a pairwise comparison undefined at the half-range distance; §§4.2–4.3 distinguish single increments from cumulative advances. The local decoder is not that comparison: it recovers a known one-sided logical age strictly below the modulus. There is no half-range premise here.
