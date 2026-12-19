# Core3 Phase 4 — probabilistic transition menus and finite horizons

Accessed 2026-11-21. Sources are comparisons, not imported proof dependencies. See the [formal results and scheduler contract](../synthesis/core3-probability.md).

## S26 — Segala and Lynch (1994)

Roberto Segala and Nancy Lynch, “Probabilistic Simulations for Probabilistic Processes,” in *CONCUR ’94*, LNCS 836, Springer, pp. 481–496. [DOI](https://doi.org/10.1007/978-3-540-48654-1_35) · [MIT-hosted conference text](https://groups.csail.mit.edu/tds/papers/Segala/CONCUR94.pdf). Same source ID as the [earlier simulation reading](observational-quotients.md#s26--probabilistic-simulation-and-bisimulation), not the expanded 1995 journal edition.

**Established, inspected definitions.** §3.1 Definitions 1–3 (PDF pp. 3–4) give discrete laws, probabilistic steps on action–target pairs with a distinguished noncompletion outcome, and nondeterministic reduction. Definition 2 allows several steps even at the same action in the simple model; §3.2 Definitions 6–7 (PDF p. 6) give a scheduler on finite execution fragments and restricted scheduler classes. The definitions were cross-checked with layout-preserving extraction. No simulation preservation proof from this paper is used here.

Core3 supplies an input command `A` first and treats the output label `O` as part of the draw. Mathematically each row is a finite presentation of a subset of normalized finite-rational laws on `O × S`, not a distribution over distributions. The projection uses *strictly positive* atom membership, not arbitrary sample-space membership (Definition 3 is phrased in terms of the sample space). Noncompletion is not an extra mass outside `O × S`; it can be modeled by an explicit failing outcome or an empty command menu. An enabled nonempty row does not let the scheduler decline to choose a branch.

## S98 — Segala (1995 thesis)

Roberto Segala, *Modeling and Verification of Randomized Distributed Real-Time Systems*, PhD thesis, MIT EECS, 1995, supervisor Nancy Lynch. [Stable thesis record](https://hdl.handle.net/1721.1/36560) · [Inspected author text](https://groups.csail.mit.edu/tds/papers/Segala/segala-phd.pdf). The [separately cataloged technical report MIT/LCS/TR-676](https://hdl.handle.net/1721.1/149815) is not the edition used for the locators below.

**Established, inspected definitions.** §4.2.1, “Probabilistic Automata” (pp. 46–47), separates selection of a transition from sampling a discrete joint label and target, and distinguishes simple and fully probabilistic automata. §4.2.2 (pp. 47–48) defines combined transitions. §5.2 (pp. 79–80) defines adversaries on finite execution fragments and applies them to generate executions; §5.6.2 (pp. 91–92) contrasts adversaries restricted to partial online information. Inspected these passages and the contents; no theorem about restricted, fair, or randomized adversaries is borrowed. Core3 takes finite menus and does not quotient them by convex closure.

## S99 — Puterman (1994), finite-horizon dynamic programming

Martin L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, first edition, 1994, print ISBN 9780471619772. [Chapter 4, “Finite-Horizon Markov Decision Processes”](https://doi.org/10.1002/9780470316887.ch4), pp. 74–118 ([Wiley-deposited DOI metadata](https://api.crossref.org/works/10.1002/9780470316887.ch4)). **Metadata verified; original chapter text and any finer locators unverified.** Wiley’s chapter and PDF routes and the distributor PDF returned 403; the original-edition library scan is access-restricted. No equation number or proof is attributed to the uninspected 1994 text.

**Established comparison in a distinct, inspected text.** Martin L. Puterman and Timothy C. Y. Chan, *Markov Decision Processes and Reinforcement Learning*, [prepublication Ch. 4, ©2025](https://chan.mie.utoronto.ca/download/1811?tmstv=1772538279), §4.1.1 eq. (4.5) gives the expected continuation recursion and §4.2.2 Algorithm 4.3, eqs. (4.22)–(4.23), gives finite-horizon optimization and argmax choices. Inspected the recurrence and algorithm, not the optimization proof; these numbers are for the draft only. Core3’s recurrence is the minimizing, terminal-payoff instance on state augmented with the supplied Moore memory, not controller synthesis. See the local paper argument for exactly which scheduler information it uses.
