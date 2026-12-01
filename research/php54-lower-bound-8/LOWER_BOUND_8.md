# Why the certified lower bound is eight

This guide describes the completed Lean proof in the unchanged audited snapshot. The earlier Python bundle is historical corroboration, not its proof certificate. For a self-contained research note, references, limitations and future work, see [RESEARCH_NOTE.md](RESEARCH_NOTE.md). For executable instructions, see [REPRODUCIBILITY.md](REPRODUCIBILITY.md).

## Exact problem and counting

The original definitions are in [ProofComplexity.lean](lean/PEqualNP/Defs/ProofComplexity.lean) and [SearchRUP.lean](lean/PEqualNP/Defs/SearchRUP.lean). A literal is a variable paired with a Boolean sign (`true` is positive); a clause is a finite set of literals; a database is a set of clauses. Under assumptions A, `UPForces` is the least closure of A under unit propagation: if all literals of a database clause except l have their complements forced, l is forced. There is no rule that immediately forces everything from complementary assumptions.

`IsRUP G C` means that, assuming the complements of all literals of C, unit propagation falsifies an existing clause D of G. A run is a list with the newest clause first; each clause is RUP in the original database plus the older clauses. Length counts every learned clause, including the empty clause and any repeated clause. Clauses can be tautological, weakened or non-minimal. No fresh variables or deletion operations occur in this model.

PHP(5,4) has variables x(i,j) for five pigeons and four holes. Each pigeon has a positive four-literal row clause; each pair of distinct pigeons has a negative two-literal collision clause in each hole. There are 20 variables and 45 distinct clauses. There are no additional clauses enforcing at most one hole per pigeon. The certificate's `phpList 5 4` has 85 entries because it lists ordered collision pairs; `phpList_formula` proves that its underlying set is exactly PHP(5,4).

## Robustness and the extra first step

For assumptions A, a stable witness U contains A, is consistent, is closed under unit propagation, and is calm: every database clause has a literal whose complement is not in U. Such a U need not satisfy every clause; it is a partial state in which propagation can neither derive a new missing literal nor falsify a clause.

Let R₀(G,A) assert the existence of a stable witness. Recursively,

Rₖ₊₁(G,A) = Rₖ(G,A) ∧ ∀ literal l, [Rₖ(G,A ∪ {¬l}) ∨ Rₖ(G,A ∪ {l})].

This is `RobS`, inherited with its central soundness theorem `robS_sound` from repository `L_meta_9208`. At each branching question at least one sign must preserve the smaller robustness depth; the predecessor at A is also required. It is not enough to verify one convenient variable or one branch globally.

The additional bridge `no_short_completion` in [SourceRobustness.lean](research/rup-minimum/SourceRobustness.lean) proves: if Rₖ(G,∅), no legal sequence of at most k learned clauses can make the empty clause RUP. Thus R₅ at the initial database alone excludes refutations of length at most six, rederiving the numerical lower bound seven by a different route. The prior result is Zamua’s `L_meta_9237` ([PR #13726](https://github.com/open-goat/pequalnp-proofs/pull/13726)), whose proof uses twenty placement restrictions and projection to PHP(4,3), not this depth-five base certificate.

The first-clause robustness strategy is inherited from `L_meta_9208`, contributed by [maximedelboo in PR #14596](https://github.com/open-goat/pequalnp-proofs/pull/14596). That PHP(4,3) proof already combines depth-two robustness after every first learned clause, complete inclusion-minimal coverage, subclause domination, symmetry transport and truncation at the first empty clause. The present work applies and adapts that strategy to PHP(5,4) at depth five; it does not originate the strategy.

The new instance-specific numerical ingredient is R₅ after **every possible first learned clause** of PHP(5,4). Suppose a refutation had length at most seven. Truncate at the first empty clause. If there is no earlier learned clause, base robustness excludes it. Otherwise remove the first chronological learned clause C. At most five further clauses precede the empty clause, over G ∪ {C}; R₅ for that database excludes the completion. This inherited accounting is mechanized generically over formulas at depth five in Claude's `AuditGlue.section_B`, in [AuditReduction.lean](research/rup-minimum/AuditReduction.lean), and handles the newest-first list convention explicitly.

## Covering all first clauses

The grid group S₅ × S₄ permutes pigeons and holes and preserves PHP. The following eleven representatives are written as signed integers, with variable x(i,j) encoded as 1 + 4i + j for zero-based i,j. They are the actual representatives in `KernelCoverage.reps`, not a positive-literal-only catalog.

| Case | Signed literals | Treatment | Robustness node theorems |
|---|---|---|---:|
| 1 | −18, −19, −20 | `KernelLearned1` | 141 |
| 2 | +16, −18, −19 | `KernelDominance2` | 135 |
| 3 | −16, −18, −19 | `KernelDominance3` | 102 |
| 4 | −16, +17, +18, +19 | `KernelDominance4` | 71 |
| 5 | +14, +15, +16, +18, +19, +20 | `KernelDominance5` | 63 |
| 6 | +12, +15, +16, +18, +19, +20 | `KernelDominance6` | 648 |
| 7 | +12, +15, +16, −18 | `KernelDominance7` | 524 |
| 8 | +12, −15, −18 | `KernelDominance8` | 237 |
| 9 | −12, −15, −18 | `KernelDominance9` | 77 |
| Row | +1, +2, +3, +4 | Original clause; database unchanged | Base |
| Collision | −1, −5 | Original clause; database unchanged | Base |

An independent computational enumeration found 4,505 minimal initial RUP clauses in these eleven disjoint orbits: 45 original clauses and 4,460 others. Those counts corroborate the catalog; they are not assumed by the Lean proof. The needed Lean statement is coverage: every non-tautological initial RUP clause C contains some orbit-catalog member M.

`CoverageSemantics.Sem` tracks partial choices of literals and a list of unexamined variables. Its general rules permit catalog hits, elimination of a UP-redundant literal in a purported minimal clause, stable-witness exclusion of non-RUP leaves, exhaustive three-way branching (absent, negative, positive), and grid-symmetry transport. A 5,378-node acyclic family of Lean theorems proves the root covering claim. Finite computations use `decide +kernel`. Non-tautological RUP clauses first shrink to an inclusion-minimal RUP subclause, so the coverage theorem applies to weakenings and non-minimal clauses too.

For a tautological C, `rob_add_taut` preserves base robustness without claiming that every tautology is automatically RUP under the repository's definition. For C containing catalog M, `rob_formula_dom` transfers R₅ from the stronger database G ∪ {M} to G ∪ {C}. Original clauses change nothing because the database is a set. Repetition in the run remains allowed; no step silently removes its unit cost. These cases are assembled by `AuditGlue.section_E`.

## Actual certificate architecture

| Layer | Modules | Certified content |
|---|---:|---|
| Core theory | 12 | Semantics, preservation, transport and certificate rules |
| Base | 19 | 48 stable witnesses; 44 robustness node theorems; initial R₅ |
| Shared pool | 9 | 60 further stable witness facts |
| Coverage | 45 | 5,378 semantic coverage nodes and its root |
| Learned case 1 | 20 | 141 robustness node theorems and its root |
| Learned cases 2–9 | 135 | The eight node counts above and their roots |
| Reduction | 2 | `AuditReduction`, `CertifiedEightReduction` |
| Assembly | 1 | `CertifiedEight` |
| **Research total** | **243** | Plus two original definition dependencies |

Stable witness sharing avoids reproving the same finite fact. Assumption antitonicity reuses a proof at stronger assumptions T to prove it at weaker A ⊆ T; the reverse direction is not asserted. Grid transport renames both the database and assumptions; internal reuse over a learned database must preserve that learned clause. Depth projection permits using a deeper fact at smaller depth. `rob_add_satisfied` reuses a base-formula proof when an assumption literal satisfies the learned clause, and that literal remains present in every descendant assumption set. `ClauseWitness` checks the added clause separately from the shared base witness. These are proved rules, not unchecked search heuristics.

Every generated node refers to earlier Lean declarations, making its dependency graph acyclic by construction. No separate ranked-DAG argument is needed. The included `BranchOnly.rob_succ_pending` is general infrastructure but is not used by the generated nodes: the actual `rob_succ_vars` steps still supply their lower-depth predecessor. Later dominance quotients and conditional cross-clause-transfer infrastructure are not part of this proof. Most state-space/DP results in the imported `StateModel` module are also not needed by the final theorem.

The three formerly conditional premises are discharged by `KernelBase.php54_rob5_base`, `KernelCoverage.php54_catalog_cover`, and the nine `php54_rob5_first` roots with symmetry and the two original classes. `CertifiedEightReduction` assembles the orbit argument; `CertifiedEight.remaining_roots` supplies the eight roots beyond case 1. The final theorem has no remaining finite hypothesis:

```lean
theorem RUPResearch.CertifiedBounds.php54_ge8 :
    ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
      IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7
```

The companion theorem states `8 ≤ ρ.length` for each legal refuting run. The historical Python bundle's 16,260 nodes and 265,835 branch witnesses count a different representation and are not directly comparable to the formal coverage and robustness-node totals above.

## Verification and limits

In a separate AI-assisted audit, Claude rebuilt all 245 modules, checked all 285 axiom reports, tested the exact statement against independently elaborated repository definitions, and ran eight discriminating Lean tamper controls. All 34 sampled `leanchecker` replays passed. See [INDEPENDENT_AUDIT_SUMMARY.md](INDEPENDENT_AUDIT_SUMMARY.md) for details and limits. This citation revision repeats integrity checks only; the bounded workflow checks belong to the earlier preparation. No Lean build was run for this revision.

The formal lower bound is eight. The separately repository-checked upper bound is 24. The upper-bound file `L_meta_9250` (MrMaleficus, PR #13389) proves its exported at-most-24 statement with a twenty-entry run; the length-20 witness mentioned in the project’s research history is that same run, constructed and Lean-verified by MrMaleficus, then extracted and re-checked by the project’s Python checkers. No length-20 bound is stated or re-checked in this release, and subsequent lower-bound-nine evidence is also outside it. The exact minimum, academic novelty and official acceptance of this contribution remain unresolved.

Claude rebuilt the complete proof in a separate AI-assisted audit environment, but also contributed a generic-over-formulas mechanization of the inherited first-clause reduction (instantiated at depth five). Claude’s earlier provenance assessment incorrectly assigned the strategy to Codex; the subsequent citation audit corrected that attribution. The public records for inherited contributions `L_meta_9208` and `L_meta_9198` disclose Claude Code assistance. No evidence establishes shared sessions between those contributors and this project’s assistants. This is not independent human academic peer review. Human-directed review and revision requests are established; a complete final manuscript read-through and publication approval remain pending. See [ATTRIBUTION_CORRECTION.md](ATTRIBUTION_CORRECTION.md).
