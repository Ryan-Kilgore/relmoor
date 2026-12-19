# Core3 Phase 5 — finite laws, couplings, and simulation

Accessed 2026-11-21. See the [local statements and checked results](../synthesis/core3-coupling.md). These sources are comparisons, not proof or software dependencies.

## S100 — Larsen and Skou, probabilistic bisimulation

Kim G. Larsen and Arne Skou, “Bisimulation through Probabilistic Testing,” *Information and Computation* 94(1), 1–28 (1991). [DOI](https://doi.org/10.1016/0890-5401(91)90030-6) · [institutional record](https://vbn.aau.dk/en/publications/bisimulation-through-probabilistic-testing) · [published-text mirror](https://www.academia.edu/84363106/Bisimulation_through_probabilistic_testing).

**Established definition, selected text inspected.** The journal-text extraction locates §2 Definition 2.1 (transition model) and §6 Definition 6.3 and Figure 4 (probabilistic bisimulation by matching transition mass to equivalence classes). Some displayed symbols are dropped in the mirror. The class-mass equation was cross-checked against §3 Definition 3.2 of the [primary 1997 BRICS comparison](https://doi.org/10.7146/brics.v4i4.18783), by Blute, Desharnais, Edalat and Panangaden. The publisher route returned 403; journal proofs and the separate preliminary edition were not inspected. The local example splits mass within a class while retaining a joint observation–successor law; no general quotient algorithm or testing-completeness theorem is used.

## S101 — Jonsson and Larsen, specification and refinement

Bengt Jonsson and Kim G. Larsen, “Specification and Refinement of Probabilistic Processes,” *LICS 1991*, 266–277. [DOI](https://doi.org/10.1109/LICS.1991.151651) · [conference abstract](https://lics.siglog.org/archive/1991/JonssonLarsen-Specificationandref.html) · [publisher record](https://ieeexplore.ieee.org/document/151651).

**Source report only.** The abstract describes permitted probability sets, satisfaction generalizing probabilistic bisimulation, and refinement by containment of represented processes. Full text was access-restricted; the exact weight-function definition and any refinement theorem locators in this edition are **unverified**. The related, inspected finite weight function is in S26 §5 (below); it pairs two laws by nonnegative pair weights whose row/column sums are the marginals and whose positive entries respect the relation. This does not identify `ProbGameMap` with specification satisfaction or containment.

## S102 — Desharnais, Edalat and Panangaden, Markov bisimulation

Josée Desharnais, Abbas Edalat and Prakash Panangaden, “Bisimulation for Labelled Markov Processes,” *Information and Computation* 179(2), 163–193 (2002), [DOI](https://doi.org/10.1006/inco.2001.2962). The [article manuscript](https://adjointschool.com/assets/papers/bisim-markov.pdf), PDF pp. 10–11, defines zigzag morphisms by exact pushforward and bisimilarity by a generalized span of zigzags on analytic spaces. Locators refer to the manuscript, not the typeset journal pages. The earlier four-author [BRICS RS-97-4 text, March 1997](https://www.brics.dk/RS/97/4/BRICS-RS-97-4.pdf), §5 Definitions 5.2–5.3 and PDF pp. 15–19 (partial proof inspection), gives the Polish-space version and constructs a joint transition on pairs with matching images and projected marginals. These are **established** comparisons, not proofs of the finite alternating law; no measurable or analytic gluing theorem is imported.

## S103 — Strassen, joint laws with given marginals

Volker Strassen, “The Existence of Probability Measures with Given Marginals,” *Annals of Mathematical Statistics* 36(2), 423–439 (1965). [DOI](https://doi.org/10.1214/aoms/1177700153) · [publisher-deposited metadata](https://api.crossref.org/works/10.1214/aoms/1177700153). Publisher full-text and scan routes returned a challenge page; theorem locators and proofs are **unverified** here. The local coupling takes existence as a premise and proves an expectation inequality; it does not derive existence from marginal inequalities. For an inspected direct discrete definition of law coupling and relation lifting, see [S30, §2 Definitions 1–2](finite-stochastic-undo.md#s30--discrete-coupling-and-relational-program-reasoning).

## S26, S98 and S99 — transition menus and scheduling

Reuse [Phase 4 provenance](core3-probability.md). **Established definitions, inspected.** Segala–Lynch, *CONCUR ’94*, §3.2 Definitions 6–7 (PDF p. 6) distinguish randomized schedulers and deterministic ones. §5 (PDF p. 10) gives the weight-function lifting and strong simulation; §5 (PDF p. 12) separately allows matching by combined steps. Core3 chooses a single matching source branch for each target branch, pairs observations through a dependent decoder, and adds forward readiness and truth. It does not import the preservation or composition theorems. The 1995 *Nordic Journal of Computing* edition (2(2), 250–273) was [located in the author’s publication record](http://profs.sci.univr.it/~segala/www/SL95-NJC.html); locators in that edition are unverified. It is distinct from S98 (Segala's 1995 thesis), §4.2 and §5.2, and from S99’s finite-horizon dynamic-programming comparison. No infinitary, measurable, temporal-logic, or partial-visibility result is used.
