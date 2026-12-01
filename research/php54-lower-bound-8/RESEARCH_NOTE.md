# A Lean-Certified Lower Bound of Eight for Minimum-Length RUP Refutations of PHP(5,4)

**Mizuho T.**  
Independent Researcher

Research note prepared for human review, 2026-11-29. Human-directed research with substantial AI assistance; see the Contribution Statement. No claim of academic novelty or official PequalNP acceptance is made.

## Abstract

We study the minimum number of clauses learned in a reverse unit propagation (RUP) refutation of the pigeonhole formula with five pigeons and four holes, using the exact definitions of the PequalNP repository. Every learned clause, including the empty clause, contributes one to the length. The repository previously established a lower bound of seven. We present an unconditional Lean theorem excluding all legal refutations of length at most seven, thereby establishing a lower bound of eight. The first-clause strategy follows maximedelboo’s `L_meta_9208` (PR #14596) [R9208], which already proves depth-two robustness after every first clause of PHP(4,3), with complete minimal-clause coverage, domination and grid symmetry. Here it is instantiated at depth five for PHP(5,4). A semantic coverage certificate reduces arbitrary non-tautological first clauses to eleven symmetry classes, of which two are original clauses and nine require learned-clause certificates. Tautologies and weakenings are handled by general preservation lemmas. The proof comprises 243 research modules and two original definition modules, all rebuilt from source in a separate AI-assisted audit. All 285 printed axiom reports contain only the three standard axioms, and all 34 sampled kernel replays passed. The audit used pinned prebuilt Mathlib dependencies. Together with a separately repository-checked upper bound of 24, the result gives the formal interval 8 ≤ L* ≤ 24. The exact minimum remains unresolved.

## 1. Introduction

A SAT proof checker can validate a supplied refutation without establishing that it is shortest. Minimum-length proof analysis asks a different question: how few learning steps could any legal proof use? Even a small formula can have a large space of intermediate clause databases, and a lower bound must cover choices that a particular solver never makes.

The pigeonhole principle provides a concrete benchmark. Five pigeons cannot occupy four holes without a collision. In the Boolean encoding considered here, x(i,j) means that pigeon i occupies hole j. The contradiction is elementary; the number of RUP steps needed to expose it is a property of the formal inference system and its counting convention. A single RUP step can internally invoke many unit-propagation deductions, so elementary combinatorial impossibility does not determine the optimum proof length.

Zamua’s PequalNP result `L_meta_9237` (PR #13726) [R9237] excludes refutations of length at most six using placement restrictions and projection to PHP(4,3). The present theorem excludes length at most seven under the same definitions. It is a strict strengthening of that repository statement, not a claim to be the first such bound in the literature. The result also does not settle `L-meta-9246`, which asks for a refutation of length at most twelve, or its opposite task `L-meta-9248`.

Following the first-clause strategy of [R9208], the main numerical step is a complete certificate of robustness after the first learned clause. Rather than explicitly enumerate every short sequence, the proof certifies a property of partial assignments that obstructs short completion. Its implementation shares stable witnesses and reuses robustness facts under proved assumption and symmetry transformations. The mathematical reduction and certificate compression are separate: compression reduces the size of the proof object but does not change the statement being established.

## 2. Related Work

The immediate formal foundations are the repository definitions [7] and maximedelboo’s `L_meta_9208` (PR #14596) [R9208]. The latter excludes PHP(4,3) refutations of length at most four using depth-two robustness after each first clause, a complete minimal-clause catalog and seven symmetry representatives. Zamua’s `L_meta_9237` (PR #13726) [R9237] proves the prior PHP(5,4) lower bound seven through twenty placement restrictions, projection to PHP(4,3) and stable partial assignments. This placement family is inherited, not introduced by the current human–AI investigation.

MrMaleficus’s `L_meta_9250` (PR #13389) [R9250] formally states existence of a PHP(5,4) refutation of length at most 24. Source inspection shows that its particular witness `p19` has twenty entries, `c0` through `c19`, with `c19` empty; we do not describe it as a length-24 witness. The interval quoted here conservatively uses the exported bound 24, without adding an upper-bound theorem or recompiling that file. Related contributions include prasincs’s `L_meta_9198` (PR #13474) [R9198], using quiet assignments to exclude PHP(4,3) runs of length at most three, and singmereal-hub’s `L_meta_9469` (PR #13922) [R9469], excluding PHP(6,5) runs of length at most ten through a nine-round adversary game. These related results are not dependencies of this release.

Haken's resolution lower bound for pigeonhole formulas is a central example of proof-system-dependent difficulty [1]. Its asymptotic resolution result is not, without a separate simulation and accounting argument, the numerical RUP bound proved here. A RUP clause can summarize a unit-propagation derivation rather than one resolution inference. Differences in auxiliary variables, deletions, formula encoding and whether initial axioms count also matter.

Clause-learning complexity is studied in terms of resolution width and restarts, for example by Atserias, Fichte and Thurley [2]. That work explains connections between learning algorithms and resolution; it does not identify this instance's minimum under the repository's precise RUP semantics. DRAT-trim [3] checks a more expressive clausal proof format and supports deletion information. Cruz-Filipe and coauthors [4] introduce LRAT hints and certified checkers in Coq and ACL2. The present work likewise separates proof generation from checking, but generates ordinary Lean propositions about robustness and coverage, not an LRAT proof trace.

Grosof, Zhang and Heule construct short DRAT proofs of pigeonhole formulas using auxiliary variables and recursive decomposition [5]. Their result concerns a different proof system and does not supply the exact optimum studied here. Sidorov and coauthors study shortest resolution proofs with branch-and-bound, symmetry handling, subsumption and dominance [6]. Their work is directly relevant to the broader search agenda, while the underlying proof system and length measure must be distinguished.

Partial-assignment extension properties and adversarial games have substantial prior literature. Beyersdorff and Kullmann [BK14, Definitions 4.11, 4.12, 4.15 and Lemma 4.16] discuss consistency families and resolution depth; their Lemma 4.16 restates a result credited there to Urquhart. That is secondary attribution: Urquhart’s original theorem was not examined directly here. Gwynne and Kullmann [GK14, Definitions 4.3, 4.5 and 5.1] study generalized unit propagation, RUP-style entailment and hardness. Beyersdorff, Galesi and Lauria [BGL10] use Prover–Delayer games for tree-like resolution on PHP; the earlier Pudlák–Impagliazzo game is credited through that accessible account. These are structural analogies, not an established equivalence with `RobS` or its learning-length soundness theorem. Neither the present team nor the repository contributor is asserted to have originated these broader ideas.

This literature review is preliminary. The verified references establish relevant context; they do not establish that the bound eight, robustness method, or compression ideas are academically novel. State-space modeling, symmetry reduction, dominance and certificate checking are established methodological themes. A separate, more comprehensive priority review would be required before making novelty claims.

## 3. Formal Definitions

### 3.1 Clauses and the pigeonhole formula

For a variable type V, a literal is an element of V × Bool. Write l̄ for the same variable with the opposite sign. A clause is a finite set of literals and represents their disjunction. A database G is a set of clauses. Repeated literals within one clause disappear by finite-set semantics, but both signs of the same variable are permitted. The empty clause is false.

For m pigeons and n holes, use V = Fin m × Fin n. PHP(m,n) consists of the row clauses {x(i,0), …, x(i,n−1)} for each pigeon i, together with {¬x(i,j), ¬x(i′,j)} for distinct pigeons i,i′ and each hole j. The encoding has no separate at-most-one-hole clauses for a single pigeon. Thus PHP(5,4) has 20 variables, five rows and forty distinct collisions. A computational list encoding contains eighty ordered collision entries and five rows, but a proved set-equality lemma connects it to the original formula.

### 3.2 Propagation and legal learning

Goldberg and Novikov [GN03] give early conflict-clause proof checking by unit propagation under assignments falsifying the candidate clause. This is historical background for the RUP concept. The exact conventions below remain those of the repository [7]; equivalence under every edge case is not inferred from a historical description.

Given G and assumptions A, `UPForces G A l` is inductively generated by two rules: every l in A is forced; and l is forced when l belongs to some D in G and the complement of every other literal in D is forced. These are the only rules. In particular, inconsistent assumptions do not automatically imply all literals through an explosion constructor.

A clause C is RUP in G exactly when there exists D in G such that every l in D has l̄ forced under assumptions {c̄ : c ∈ C}. In symbols,

IsRUP(G,C) ⇔ ∃D ∈ G, ∀l ∈ D, UPForces(G, C̄, l̄).

A list ρ is a legal RUP run when every learned clause is RUP over the initial formula and all chronologically older learned clauses. The Lean list is stored newest first. A refutation is a legal run containing the empty clause; it need not end there in the untruncated list. Its length is the list length, including the empty clause and any repeated clauses. There is no width or minimality restriction, no deletion step, and no fresh variable outside the fixed type. Let L*(G) be the minimum such length when a refutation exists.

### 3.3 Stable witnesses and robustness

A set U of literals is **consistent** if it never contains both signs of a variable. It is **closed** for G if it contains every consequence of a unit step whose other clause literals have their complements in U. It is **calm** if each D in G has a literal l with l̄ not in U. Calmness excludes a falsified clause but allows unresolved clauses. A stable witness is a consistent, closed, calm U extending the assumptions A. It is a partial propagation state, not a satisfying total assignment of the unsatisfiable formula.

Define R₀(G,A) by the existence of such a witness, and recursively define

Rₖ₊₁(G,A) ⇔ Rₖ(G,A) ∧ ∀l, [Rₖ(G,A ∪ {l̄}) ∨ Rₖ(G,A ∪ {l})].

The predicate is `RobS` in Lean, inherited from [R9208]; the analogy with depth, consistency families and generalized propagation in [BK14, GK14, BGL10] does not identify these predicates. It resembles an adversarial branching game: whichever variable is queried, some sign must retain the smaller depth. The predecessor at unchanged A is explicitly part of the recurrence. The current certificates prove it as well as every variable's branch obligation.

## 4. Mathematical Framework

### 4.1 Inherited soundness and the length bridge

The inherited theorem `robS_sound` says that Rₖ(G,A) supplies a stable witness extending A after any legal k-clause learning sequence over G. The proof inducts over the recurrence and handles the new learned clause using its RUP justification. This is prior repository mathematics from maximedelboo’s `L_meta_9208` [R9208].

The local theorem `no_short_completion` combines that soundness result with depth projection and the original `IsRUPRun` relation:

**Completion obstruction.** If Rₖ(G,∅) and β is a legal run with |β| ≤ k, then the empty clause is not RUP in G together with β.

To see the final step, a stable closed witness contains every unit-propagation consequence of its assumptions. If the empty clause were RUP, some database clause would have all literal complements in that witness, contradicting calmness. Consequently Rₖ(G,∅) excludes refutations of length at most k+1. This distinction between clauses before the empty clause and the empty clause's own cost is essential.

### 4.2 Preservation lemmas

Robustness is antitone in assumptions: if A ⊆ B, then Rₖ(G,B) implies Rₖ(G,A). A witness extending B also extends A; the recursive branching obligations preserve that inclusion. Depth can also be decreased. These facts justify reusing already certified nodes at weaker assumptions or smaller depth; they do not justify moving from weaker to stronger assumptions.

The UP/RUP domination lemmas `up_dom` and `rup_dom` are inherited verbatim from [R9208]. The local `rob_formula_dom` extends domination to `RobS` at arbitrary depth. Formula domination transfers robustness in a different direction. Suppose every clause D of a weak formula has a subclause E in a strong formula. Then robustness of the strong formula implies robustness of the weak formula. At depth zero, a stable witness for the strong formula is calm for the weak clauses. A putative unit trigger in a weak clause either triggers its strong subclause or contradicts the calmness of that subclause. Induction extends the result to all depths. In particular, if M ⊆ C, robustness of G ∪ {M} implies robustness of G ∪ {C}.

Adding a tautological clause preserves robustness: consistency prevents it from being falsified, and any unit consequence it requests is already present. This statement is about preservation, not an assumption that arbitrary tautologies are RUP in the repository's unusual treatment of inconsistent assumptions.

The earlier PHP(4,3) proof already has `up_map`, `rup_map` and `Pm_transport` [R9208]. The local arbitrary-bijection development generalizes transport to `RobS` over variable types. A bijection of variables transports clauses, databases and assumptions, preserving robustness. Independent permutations of the pigeons and holes preserve PHP(m,n). When a learned clause is present, it must be transported too. Internal symmetry reuse over the same learned database therefore requires a permutation that stabilizes that clause.

### 4.3 First-clause reduction and minimal coverage

The mathematical principle is inherited from [R9208], notably `Pm_of_rob`, `main3`, `extract` and `finish`. Its catalog argument uses `L1_complete`, `dom1`, `rup_dom` and `Pm_transport`; it covers 238 inclusion-minimal initial clauses using seven representatives for PHP(4,3). The new instance uses eleven classes and a 5,378-node semantic coverage certificate for PHP(5,4). Claude’s `AuditGlue` mechanizes the inherited reduction generically over formulas at depth five; it is not the origin of the first-clause argument.

**First-clause principle.** If R₅(F,∅) and R₅(F ∪ {C},∅) for every C with IsRUP(F,C), then F has no refutation of length at most seven.

Take a hypothetical short refutation and truncate at its first chronological empty clause. If no clause precedes it, the base completion obstruction applies. Otherwise let C be the first clause. At most five remaining learned clauses precede the empty clause over F ∪ {C}. The completion obstruction for that extended database gives a contradiction. `AuditGlue.run_concat` and `extract_empty` account formally for the newest-first list representation.

To prove the universal first-clause premise, it suffices to cover non-tautological initial RUP clauses by subclauses drawn from a certified catalog. Every finite RUP clause has an inclusion-minimal RUP subclause. Tautologies are handled separately, and formula domination lifts the catalog result to arbitrary larger clauses. Original clauses can be learned again without changing the set database. Repeated steps remain allowed by the run lemmas and still count toward the stated bound.

## 5. Certified Lower Bound

Let F = PHP(5,4). The exact final theorem, with repository namespaces opened, is:

```lean
theorem RUPResearch.CertifiedBounds.php54_ge8 :
    ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
      IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7
```

The companion `php54_length_ge8` states that every legal refuting ρ satisfies `8 ≤ ρ.length`. No research predicate appears in these conclusions; they refer only to the repository's original mathematical objects and ordinary Lean/Mathlib types.

The proof discharges three premises of the generic conditional reduction:

1. `KernelBase.php54_rob5_base` proves R₅(F,∅).
2. `KernelCoverage.php54_catalog_cover` proves that every non-tautological C with IsRUP(F,C) contains a member of the catalog of grid orbits.
3. Nine learned-clause roots prove R₅(F ∪ {M},∅) for the nine non-original representatives. The two original representatives use the base result. Grid transport extends all eleven cases to their full orbits.

The representatives include purely negative, mixed-sign and purely positive clauses. Encoding x(i,j) as 1+4i+j, the nine non-original representatives are

```text
{-18,-19,-20}                 {+16,-18,-19}
{-16,-18,-19}                 {-16,+17,+18,+19}
{+14,+15,+16,+18,+19,+20}      {+12,+15,+16,+18,+19,+20}
{+12,+15,+16,-18}             {+12,-15,-18}
{-12,-15,-18}
```

The original representatives are the row {+1,+2,+3,+4} and collision {−1,−5}. Independent enumeration found eleven disjoint orbits totaling 4,505 minimal initial clauses, 45 original and 4,460 non-original. Exactness and cardinality are useful cross-checks; the Lean argument only requires the proved coverage and per-representative robustness.

`CertifiedEightReduction.orbit_roots` and `php54_ge8_from_eight_roots` assemble case 1, the two original classes and the remaining eight cases. `CertifiedEight.remaining_roots` supplies those eight concrete facts. Claude's `AuditGlue.section_E` converts catalog coverage into the universal first-clause premise, and `section_B` gives the exclusion. All formerly external finite assumptions are thus discharged by actual Lean terms. The final theorem is unconditional.

## 6. Certificate Architecture

The 243 research modules form an acyclic import graph over two repository definition modules. Twelve core modules provide semantics and preservation lemmas; nineteen base modules certify the initial robustness; nine modules hold a shared stable-witness pool; forty-five certify coverage; twenty certify learned case 1; 135 certify learned cases 2–9; two perform the reduction; one performs final assembly.

The base certificate contains 44 robustness-node theorems and 48 finite stable witnesses. The shared pool adds 60 stable witness facts. Each stable leaf is checked against the concrete formula encoding by kernel reduction of a decidable proposition. `phpList_formula` connects that encoding to the original PHP definition. The finite computations use `decide +kernel`, not `native_decide` or a custom axiom.

Coverage is represented by 5,378 `Sem` node theorems. A node describes clauses consistent with already chosen literals and a remaining-variable list. Its rules are: discharge a catalog subclause hit; reject a purported minimal clause with a redundant literal; reject a complete non-RUP candidate using a stable witness; split into absent, negative and positive choices for a variable; or transport a region by a grid symmetry. Non-tautology makes the three-way split exhaustive. The symmetry rule proves the required inverse catalog closure. The root gives global coverage after the minimal-subclause argument.

The nine learned roots contain respectively 141, 135, 102, 71, 63, 648, 524, 237 and 77 robustness-node theorems. Nodes use exhaustive variable cases with a lower-depth predecessor and a certified sign for each of the twenty variables. Assumption antitonicity and symmetry redirect obligations to already established facts. These are mathematical implications instantiated by proof terms, not assertions that similar-looking search states are equivalent.

Shared stable witnesses reduce duplicated finite checks. The learned clause can be checked separately using `ClauseWitness`, which establishes either a true literal or two distinct not-false literals. The first situation gives immediate satisfaction; the second prevents both falsity and a missing unit consequence. The satisfied-clause rule `rob_add_satisfied` transfers base robustness when the assumptions already contain a satisfying literal of the learned clause. That literal persists as assumptions grow in recursive branches. Internal learned-formula symmetry reuse additionally proves that the learned clause is stabilized.

Ordinary Lean declarations may refer only to earlier declarations, so generated node reuse is acyclic by construction. No separate ranked-DAG proof is needed for these certificates. The imported general `BranchOnly.rob_succ_pending` lemma is not used by the generated nodes; predecessor elimination must not be credited with their actual size. Later dominance quotients, conditional cross-clause transfer and a separate ranked-certificate framework are external follow-up work. Much of the imported `StateModel` DP theory is also unnecessary to this theorem, although its variable-map infrastructure participates in the dependency closure.

The old Python bundle had 16,260 nodes and 265,835 branch witnesses. Those quantities describe a different representation and are not directly comparable to the coverage and robustness theorem counts above. Python generation could be incorrect without making a false theorem acceptable to Lean: the emitted terms must establish their claimed propositions under the original definitions.

## 7. Separate AI-Assisted Verification and Reproducibility

Claude's audit [8] examined the frozen `lower-bound-8-v2` snapshot and rebuilt all 245 modules in an isolated output tree. The sum of sequential module compilation times was 4,612.91 seconds, approximately 77 minutes; peak reported working set was 2,062 MB per Lean process. The final module alone took 6.35 seconds. All 285 printed axiom reports listed exactly `propext`, `Classical.choice` and `Quot.sound`. No unresolved finite hypothesis or unapproved axiom remains.

The audit separately elaborated the expected statement using only the original definitions and then applied the research theorem. Attempting to substitute the next stronger length exclusion failed. Eight Lean tamper controls behaved as expected: six forged proof changes were rejected, while an injected axiom and `sorry` were detected through their axiom dependencies. Independent catalog enumeration agreed with the eleven orbit classes. The prior optimized-Python checker vulnerability was retested and its repair confirmed, although that checker is outside the formal trust chain.

All 34 sampled `leanchecker` replays passed in a separate 557-second campaign. The sample covered the final assembly, all eleven certified roots and heavy certificate files; it was not a fresh whole-import-closure replay or a second independently implemented kernel. Of 243 research oleans, 234 were bit-identical to the original recorded outputs, including the final theorem and all generated certificate modules. The nine remaining handwritten modules also rebuilt successfully. The audit verified all 740 hashes in the frozen manifest.

This release preserves all 245 mathematical sources byte-for-byte, including historical comments. Its new documentation supersedes outdated comments about the conditional stage without altering the audited sources. The local checkout commit `da1ff5d95163b1aa9bf27e0706183b3b71cfefda` was verified; definition/configuration Git blobs agree with the audited Windows files after CRLF-to-LF normalization. Exact audited bytes, normalized provenance and the new release manifest are recorded separately.

Lean is pinned to 4.36.0 and Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The audit trusted prebuilt pinned dependency oleans; it did not rebuild Mathlib from source. [REPRODUCIBILITY.md](REPRODUCIBILITY.md) supplies toolchain installation, dependency/cache setup, ordered compilation, bounded resume, independent statement elaboration and axiom checks. Earlier publication preparation performed hash checks, a two-definition smoke build and statement/axiom checks over explicitly reused audited research artifacts. This citation revision performs integrity and documentation checks only; no Lean compilation was run. The original independent audit remains the complete compilation evidence for the identical source set.

Claude rebuilt the complete proof in a separate AI-assisted audit environment, but also contributed a generic-over-formulas mechanization of the inherited first-clause reduction (instantiated at depth five). Claude’s earlier provenance assessment incorrectly assigned the strategy to Codex; the subsequent citation audit corrected that attribution. The public records for inherited contributions `L_meta_9208` and `L_meta_9198` disclose Claude Code assistance. No evidence establishes shared sessions between those contributors and this project’s assistants. This is not independent human academic peer review. Human-directed review and revision requests are established; a complete final manuscript read-through and publication approval remain pending. See [ATTRIBUTION_CORRECTION.md](ATTRIBUTION_CORRECTION.md) for the dated correction.

Separate AI-assisted audit, Lean kernel verification and human academic peer review answer different questions. The first supplies separate checking activity, the second validates formal derivations within its trust base, and the third remains invited. None establishes historical novelty or official repository acceptance by itself.

## 8. Limitations

The established formal interval is **8 ≤ L*(PHP(5,4)) ≤ 24**: the lower endpoint is this release; the upper endpoint is the separately repository-checked `L_meta_9250`, not a new upper-bound proof included here. The project’s research records also mention a length-20 witness. According to those records, it is the twenty-entry list `p19` constructed and Lean-verified by MrMaleficus in [R9250] (PR #13389), extracted and re-accepted by the project’s Python checkers, not a separately discovered refutation. [R9250]’s internal declaration `d19` states `IsRUPRun` for that list, whose newest entry is the empty clause; its exported theorem states only the bound 24. This release neither states nor re-checks a length-20 bound, so the formal interval quoted here keeps 24. Subsequent computational evidence supports nine, but its full instance certification and independent audit remain outstanding. No particular candidate optimum, including thirteen, is assumed.

The proof does not solve the length-at-most-twelve task or its negation. Its numerical certificates concern PHP(5,4), despite the generality of several semantic lemmas. Source size and compilation cost remain substantial, and broad scalability is unestablished. The 245-module architecture is incompatible with the conventional one-file, 512-KiB PequalNP submission route without a separately approved integration or decomposition strategy. The result is not represented as merged or officially Checked by that repository.

The audit's prebuilt dependency trust, sampled replay and lack of a second kernel are explicitly retained. The literature review is preliminary and there has been no human academic peer review. These limits delimit the evidence and claim; they do not change the theorem Lean checked.

## 9. Future Work

The following agenda records subsequent work and proposed directions. It was not executed during publication preparation. “Later Lean” means formalization reported by the active research checkpoint and visible in external source files, not part of this audited release. “Computational” is not interchangeable with a completed numerical Lean theorem. The human-proposed nested-DP integration is recorded as human-reported, without reconstructing conversational derivations from unreviewed records.

### 9.1 Completing certification toward nine

**Established mathematics and later Lean.** General adaptive lookahead and exceptional-triangle reductions are reported formalized in the external `AdaptiveNineReduction`, `ExceptionalTriangleReduction`, `LookaheadDominance` and `CertifiedNineReduction` modules. A concrete pair is formally reported R₄ but not R₅ (`KernelFailure1638`), so universal R₅ after every pair is not the right target. For initially legal clauses, an R₅ pair can yield R₄ after a third clause through the learning preservation lemma and justified reordering. The final numerical bound-nine reduction remains conditional on universal adaptive obligations.

**Computational evidence.** The active checkpoint records 4,252 reduced initial-pair classes: 4,192 positive R₅ cases and sixty exceptional classes; 185 new-pair classes; forty-four exceptional-triangle classes; and 15,967 dynamically new minimal third-clause checks across sixty sweeps. The latter and triangle checks passed R₄ in the recorded computation, with separate reference checks of legality/minimality for the new third clauses. These counts and full instance coverage have not received this release's Lean certification or independent audit.

**Hypothesis and obstacles.** Adaptive two/three-step lookahead may certify nine while avoiding a false uniform pair invariant. Mathematical work must connect every arbitrary legal prefix to the certified cases, including newly enabled clauses, tautologies and weakenings. Engineering work must turn large shared computations into manageable acyclic kernel proofs. The existing one-pair compression experiment is not a reliable estimate of total campaign cost. No larger compilation campaign is authorized by this publication task.

### 9.2 Nested dynamic programming

Abstraction heuristics and additive pattern databases are established search methods [FKH04, KD08]; applying them soundly to these exact RUP transitions remains a separate obligation.

**Established mathematics and formal foundations.** The broader investigation has an exact shortest-path/DP view of clause-database states and robustness soundness. A database G, the scalar depth of a robustness certificate for G, a certified lower bound on remaining length, and the true remaining distance d(G) are different objects. The outer state must retain enough information to determine legal successor clauses. An inner DP can memoize robustness over partial assumptions for a fixed database.

**Proposal and evidence.** The human proposes integrating those two recursions so that robustness supplies admissible information to the outer transition system. The separate recurrences and small-instance investigations are foundations; no complete nested algorithm or improved numerical theorem is established by this release. In particular, equal robustness values do not imply equivalent successor sets or equal distances.

**Obstacles.** A sound integration needs explicit state equivalence, admissibility of every propagated bound, monotonicity with the correct direction, and completeness of any pruning or search termination argument. It must also prove that reuse across changing databases preserves its hypotheses. Engineering challenges are canonical database representation, cache invalidation, memory growth and making the inner cost smaller than the search it saves. Scalar robustness alone is not asserted to be a sufficient Markov state.

### 9.3 Compatibility graphs and higher-order failures

**Established/later-formal foundations.** The reported exceptional-triangle reduction uses the fact that triples containing a suitable robust pair need no separate full triple certificate, when initial legality and reordering conditions hold. This is narrower than an arbitrary graph-pruning principle.

**Computational evidence.** The external expansion of the sixty exceptional classes has 2,880 vertices, 115,200 edges, degree eighty and 61,440 triangles; symmetry reduces the relevant representative third occurrences to forty-four classes. These graph counts are external computational evidence, not Lean facts in this package.

**Proposal and obstacles.** Minimal robustness-failure configurations could be represented by inclusion-minimal failure sets or hyperedges, using symmetry to reduce higher-order verification obligations. Pairwise compatibility does not ensure a jointly realizable collection: shared literals and transition origins may impose constraints visible only on larger sets. Initially legal clauses must be distinguished from clauses enabled only by earlier learning. Mathematical obstacles include sound minimal-failure characterizations and completeness of higher-order pruning. Engineering obstacles include orbit canonicalization, hyperedge growth and compact provenance for witnesses. No arbitrary hypergraph pruning rule is claimed sound.

### 9.4 Restriction and overlap optimization

**Established/formal foundations.** Earlier state-space work recorded restriction-based distance lower bounds, exact DP recurrences, shared-cost inequalities and a clause-origin criterion. Those general results are foundations for the broader research program; they do not supply the numerical certificate of eight. A global step can help multiple restrictions, so restricted distances must not be added without a proved accounting rule.

**Evidence and proposals.** Small-instance experiments and negative controls motivated studying complete restricted intermediate state spaces rather than only their initial costs. The twenty placement restrictions come from Zamua’s [R9237]. Building on that family, the human proposed analyzing overlaps, alternative families and complete restricted intermediate state spaces. Synchronized abstractions, shared signed-literal compatibility, dynamic weights and state-dependent restriction-family selection might improve admissible aggregation. No resulting stronger PHP(5,4) numerical theorem is claimed here.

**Obstacles.** One must prove projection soundness for each transition and the cost-partition inequalities that limit simultaneous progress, including positive and mixed literals. Stronger weights require certified step bounds at every applicable state. An optimized family must still cover the obligations used in the lower-bound argument. Additive pattern databases [FKH04] and state-dependent cost partitioning [KD08] supply established search background, not automatic admissibility for RUP. Engineering challenges include exact/certified pattern databases and avoiding the full product-state explosion. Structural overlap is richer information than a vector of scalar subproblem costs.

### 9.5 Reusable robustness certificate compression

**Used and audited here.** Shared stable witnesses, assumption antitonicity, depth projection, grid transport, satisfied-clause transfer and separate learned-clause checks are actual proof ingredients. They already demonstrate reusable sound rules, without claiming novelty.

**Later formalizations and evidence.** The active checkpoint reports separate dominance-order and quotient theory, conditional cross-clause transfer, and ranked robustness DAG lemmas in modules outside this release. A recorded difficult-pair pilot reduced branching work through reuse and dominance, but did not deliver its concrete complete Lean pair certificate. These later results are neither dependencies of the lower-bound-eight theorem nor covered by its audit.

**Proposal and obstacles.** A reusable certificate library could expose explicit sufficient transfer conditions and stable witnesses across many formulas. Mathematical obstacles are preserving the database/assumption relation and well-foundedness of reuse; semantic implication alone is not a substitute for a proved robustness transfer rule. Engineering obstacles are proof-term size, shared pool organization, dependency fan-out and kernel elaboration cost. Compression must preserve inspectable witnesses, not hide unverified assertions in the generator.

### 9.6 The exact minimum

Exact resolution-proof search, including symmetry handling, is investigated by Peitl and Szeider [PS21] and Sidorov and coauthors [6]. Their proof system and length conventions differ from this RUP model.

**Established status.** Eight and the external repository upper bound 24 delimit the formal interval. [R9250]’s twenty-entry witness and the lower-nine computational investigation do not replace the stated endpoints in this release; the witness’s construction and existing Lean verification belong to MrMaleficus, while this project extracted and rechecked it in Python.

**Proposal and obstacles.** Certified state-space search, branch-and-bound, admissible DP heuristics, symmetry-aware enumeration, subsumption reduction and robustness-guided search could improve either endpoint. Upper bounds need explicit checked legal runs. Lower bounds need exhaustive coverage or a sound invariant that excludes all shorter runs. State merging and subsumption pruning require proofs that optimal solutions are not lost; implementation must control an enormous database space and produce compact independently checkable evidence. No proposed value is presumed optimal.

### 9.7 Beyond PHP(5,4)

**Established/formal foundations.** Robustness soundness, assumption weakening, formula domination and bijective renaming have general statements. The specific grid automorphisms, catalog and finite numerical roots exploit pigeonhole structure. Generality of a lemma does not make the numerical certificates general.

**Proposal and evidence limits.** Larger PHP instances and other structured unsatisfiable CNFs are natural tests for reusable lower-bound certificates and shared-state reasoning. This release supplies no general asymptotic improvement or broad performance benchmark. Mathematical work must identify replacement symmetries and invariants where the grid is absent. Engineering work must address certificate size, search complexity and verification cost. These are proof-complexity research directions, not a general solution to P versus NP.

## 10. Conclusion

The completed theorem rules out every legal repository-defined RUP refutation of PHP(5,4) with at most seven learned clauses. Its proof adapts maximedelboo’s first-clause robustness strategy [R9208] to depth-five PHP(5,4), with an eleven-class catalog, complete semantic coverage and nine concrete learned-clause robustness certificates. A separate AI-assisted audit rebuilt the full unchanged source closure and checked the statement and axiom dependencies. The release separates that verified lower bound from later computations and research proposals. Determining the exact minimum and making the framework scale remain open objectives.

## Contribution Statement

The human researcher supplied research framing and conceptual directions, including shortest-path analysis, complete restricted state spaces, overlap, alternative restrictions and robustness dominance. These attributions are currently classified as human-reported where the underlying conversation records have not been reviewed. Relevant conversation records are intended to be made available for contribution-provenance review following privacy redaction and verification. GPT assisted with discussion and planning. Codex adapted the inherited first-clause argument of maximedelboo [R9208] to PHP(5,4) and implemented local robustness-level generalizations, experiments, coverage, shared witnesses and concrete depth-five certificates. The strategy itself is prior work. The twenty placement restrictions underlying the broader research agenda are due to Zamua [R9237]. Claude independently enumerated and audited relevant objects, identified the optimized-Python checker defect, and contributed the generic-over-formulas Lean mechanization of the inherited first-clause reduction used in the final assembly. Codex completed the finite certificates and remediation. Lean checked the proof terms using pinned Mathlib infrastructure.

The final proof does not require every human-proposed research direction. Later nested DP is a human-reported proposal; later graph derivations and formalizations are separately attributed and scoped. Claude rebuilt the complete proof in a separate AI-assisted audit environment, but also contributed a generic-over-formulas mechanization of the inherited first-clause reduction (instantiated at depth five). Claude’s earlier provenance assessment incorrectly assigned the strategy to Codex; the subsequent citation audit corrected that attribution. The public records for inherited contributions `L_meta_9208` and `L_meta_9198` disclose Claude Code assistance. No evidence establishes shared sessions between those contributors and this project’s assistants. This is not independent human academic peer review. Human-directed review and revision requests are established; a complete final manuscript read-through and publication approval remain pending. [CONTRIBUTION_HISTORY.md](CONTRIBUTION_HISTORY.md) maps participants to actual final proof components and records both the first-clause strategy correction and the narrower `rob_learn` correction. Mizuho T. is the approved human author, affiliated as Independent Researcher; AI systems are disclosed contributors to the work, not human authors. AI assistance included drafting this manuscript. Final human approval remains pending. No missing quotation, date, author identity or priority claim is inferred.

## References

Checked for this revision on 2026-11-29 using the citation audit’s recorded verification levels and selected additional primary-source checks. Metadata/abstract inspection is not a full-text or theorem verification. Published versions are cited where verified; [BK14] deliberately cites the extended text containing the numbered results examined. The exact relationship of that literature to `RobS` remains unresolved. No inaccessible original is represented as directly read.

1. Armin Haken. **The intractability of resolution.** *Theoretical Computer Science* 39 (1985), 297–308. [DOI](https://doi.org/10.1016/0304-3975(85)90144-6). Scope: bibliographic and abstract-level background, not a new verification of its proof.
2. Albert Atserias, Johannes Klaus Fichte, and Marc Thurley. **Clause-Learning Algorithms with Many Restarts and Bounded-Width Resolution.** *JAIR* 40 (2011), 353–373. [DOI](https://doi.org/10.1613/jair.3152); [author-hosted text](https://www.cs.upc.edu/~atserias/papers/clauselearning/jair.pdf). Text examined in the citation audit.
3. Nathan Wetzler, Marijn J. H. Heule, and Warren A. Hunt, Jr. **DRAT-trim: Efficient Checking and Trimming Using Expressive Clausal Proofs.** SAT 2014, LNCS 8561, 422–429. [DOI](https://doi.org/10.1007/978-3-319-09284-3_31); [project](https://www.cs.utexas.edu/~marijn/drat-trim/). Metadata/project description scope.
4. Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann, and Peter Schneider-Kamp. **Efficient Certified RAT Verification.** CADE 26, LNCS 10395 (2017), 220–236. [DOI](https://doi.org/10.1007/978-3-319-63046-5_14); [preprint](https://arxiv.org/abs/1612.02353v2). Published metadata and abstract scope; supersedes the preprint-only citation.
5. Isaac Grosof, Naifeng Zhang, and Marijn J. H. Heule. **Towards the shortest DRAT proof of the Pigeonhole Principle.** POS 2022 informal proceedings, FLoC 2022. [Program/proceedings](https://easychair.org/smart-program/FLoC2022/volume10.html); [arXiv:2207.11284](https://arxiv.org/abs/2207.11284). Metadata and abstract scope.
6. Konstantin Sidorov, Koos van der Linden, Gonçalo Homem de Almeida Correia, Mathijs de Weerdt, and Emir Demirović. **How to Discover Short, Shorter, and the Shortest Proofs of Unsatisfiability: A Branch-and-Bound Approach for Resolution Proof Length Minimization.** *JAIR* 86 (2026). [DOI](https://doi.org/10.1613/jair.1.22128); [preprint](https://arxiv.org/abs/2411.07955). Published metadata verified in the citation audit; claims about search methods are abstract-level. No unverified article number is supplied.
7. PequalNP contributors. **Original definitions**, audited checkout `da1ff5d95163b1aa9bf27e0706183b3b71cfefda`: [ProofComplexity](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Defs/ProofComplexity.lean), [SearchRUP](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Defs/SearchRUP.lean). Repository result contributions are individually cited below.
8. Claude. **Separate AI-assisted audit of the lower-bound-eight v2 snapshot**, 2026-11-29. Unpublished local records; [sanitized summary](INDEPENDENT_AUDIT_SUMMARY.md) and [subsequent attribution correction](ATTRIBUTION_CORRECTION.md). Not a public archived audit or human peer review.

**[GN03]** E. Goldberg and Y. Novikov. **Verification of Proofs of Unsatisfiability for CNF Formulas.** DATE 2003, 886–891. [DATE archive text](https://past.date-conference.com/proceedings-archive/2003/DATE03/PDFFILES/09D_2.PDF). Text supports the early conflict-clause/BCP verification account.

**[BK14]** Olaf Beyersdorff and Oliver Kullmann. **Hardness measures and resolution lower bounds.** Extended version, arXiv:1310.7627v2 (2014). [Text](https://arxiv.org/html/1310.7627v2). Definitions 4.11, 4.12, 4.15 and Lemma 4.16 support the depth/partial-assignment analogy; the Urquhart attribution is secondary through this text. No equivalence to `RobS` is claimed.

**[GK14]** Matthew Gwynne and Oliver Kullmann. **Generalising unit-refutation completeness and SLUR via nested input resolution.** *Journal of Automated Reasoning* 52(1) (2014), 31–65. [DOI](https://doi.org/10.1007/s10817-013-9275-8); [examined extended text](https://arxiv.org/abs/1204.6529v5). Definitions 4.3, 4.5 and 5.1 support generalized-propagation/hardness background.

**[BGL10]** Olaf Beyersdorff, Nicola Galesi, and Massimo Lauria. **A lower bound for the pigeonhole principle in tree-like Resolution by asymmetric Prover–Delayer games.** *Information Processing Letters* 110(23) (2010), 1074–1077. [DOI](https://doi.org/10.1016/j.ipl.2010.09.007); [accessible text](https://eprints.whiterose.ac.uk/74432/2/tree-like-php.pdf). The earlier Pudlák–Impagliazzo game is credited through this examined account, not a claim to have read its original paper.

**[FKH04]** Ariel Felner, Richard E. Korf, and Sarit Hanan. **Additive Pattern Database Heuristics.** *JAIR* 22 (2004), 279–318. [DOI](https://doi.org/10.1613/jair.1480). Metadata/abstract scope; methodological background only.

**[KD08]** Michael Katz and Carmel Domshlak. **Optimal Additive Composition of Abstraction-based Admissible Heuristics.** ICAPS 2008. [AAAI proceedings PDF](https://cdn.aaai.org/ICAPS/2008/ICAPS08-022.pdf). Title, authors, venue, abstract and introduction checked in the accessible proceedings PDF on 2026-11-30 for state-dependent action-cost partitioning; no full-paper verification is claimed. No claim that its planning results transfer automatically to RUP.

**[PS21]** Tomáš Peitl and Stefan Szeider. **Finding the Hardest Formulas for Resolution.** *JAIR* 72 (2021), 69–97. [DOI](https://doi.org/10.1613/jair.1.12589). Metadata/abstract scope; exact resolution-search context only.

**[R9208]** maximedelboo. **`L_meta_9208`: PHP(4,3) lower bound five and the first-clause robustness strategy.** [PR #14596](https://github.com/open-goat/pequalnp-proofs/pull/14596); [source at audited checkout](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Outside/L_meta_9208.lean). Public repository contribution; handles identify contributors without inferring real-world identities.

**[R9237]** Zamua. **`L_meta_9237`: PHP(5,4) lower bound seven via twenty placement restrictions.** [PR #13726](https://github.com/open-goat/pequalnp-proofs/pull/13726); [source at audited checkout](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Outside/L_meta_9237.lean). Public repository contribution; handles identify contributors without inferring real-world identities.

**[R9250]** MrMaleficus. **`L_meta_9250`: PHP(5,4) formal upper-bound statement 24.** [PR #13389](https://github.com/open-goat/pequalnp-proofs/pull/13389); [source at audited checkout](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Outside/L_meta_9250.lean). Public repository contribution; handles identify contributors without inferring real-world identities.

**[R9198]** prasincs. **`L_meta_9198`: PHP(4,3) exclusion through length three using quiet assignments.** [PR #13474](https://github.com/open-goat/pequalnp-proofs/pull/13474); [source at audited checkout](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Outside/L_meta_9198.lean). Public repository contribution; handles identify contributors without inferring real-world identities.

**[R9469]** singmereal-hub. **`L_meta_9469`: PHP(6,5) exclusion through length ten.** [PR #13922](https://github.com/open-goat/pequalnp-proofs/pull/13922); [source at audited checkout](https://github.com/open-goat/pequalnp-proofs/blob/da1ff5d95163b1aa9bf27e0706183b3b71cfefda/lean/PEqualNP/Outside/L_meta_9469.lean). Public repository contribution; handles identify contributors without inferring real-world identities.

## Supplementary Materials

The source package contains 243 research Lean files, two original definition files, pinned configuration, compilation order, a reproduction driver, source and release manifests, a concise proof guide, audit summary and contribution record. [README.md](README.md) is the entry point. No compiled oleans, Mathlib cache, historical experiment bundle, private logs, audit mutants or lower-bound-nine proof sources are shipped.

`SOURCE_HASHES.json` identifies every unchanged mathematical source. `PROVENANCE.json` identifies the audited snapshot, verified local repository commit, normalized Git comparisons and all dependency pins. `MANIFEST.json` covers all public files except itself. Internal integrity reports, submission feasibility analysis and publication checklist are kept outside the public ZIP. A public release URL has not yet been assigned.
