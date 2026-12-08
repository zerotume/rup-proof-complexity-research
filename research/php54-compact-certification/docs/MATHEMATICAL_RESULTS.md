# Mathematical results index

Every substantive mathematical statement of the compression study, with its exact status.
Lean names are in namespace `PEqualNP.Outside.L_pcx_726` unless stated; files are under `lean/`.

**Status labels**
- **LEAN**: kernel-checked in this package; axioms only `propext`, `Classical.choice`, `Quot.sound`.
- **LEAN (inherited)**: kernel-checked, taken unchanged from earlier work.
- **WRITTEN**: a written argument only; not formalised.
- **NUMERIC**: a finite computation in Python; it predicts, it does not prove.
- **CONJ**: a conjecture.
- **IDEA**: a research direction.

**Origin labels**
- **INH**: inherited.
- **AI**: derived in this study by Claude, an AI system.
- **HUMAN**: a direction proposed by the human researcher.
- **EST**: an established technique; see the report's related-work section.

No novelty is claimed. The literature review (report §14) found close relatives for several items, which are named below.

*Revised for v2.0.0-rc1 after Codex's independent audit:*
- the R-cores proof sketch had an off-by-one in its budget inequality (F03);
- genericity is now stated with its finiteness premises (F05);
- R0, W1 and N4 carry the audit's qualifications;
- inherited and local robustness lemmas are distinguished (F13).

None of these changes affects a Lean statement or proof.

## 0. Setting and notation

Fix a variable type `W` with decidable equality, literals `W × Bool`, clauses `Finset (W × Bool)`, and a clause set `G`. `negLit` flips the sign. `UPForces G A l` and `IsRUP G C` are the upstream PequalNP definitions:
- `UPForces G A l`: unit propagation from the assumptions `A` derives `l`.
- `IsRUP G C`: assuming the negations of `C`'s literals, unit propagation falsifies some clause of `G`.

`IsRUPRun G ρ` is a list of clauses, each RUP with respect to `G` plus the clauses learned before it. Its length counts learned clauses, including the empty clause.

For a set of literals `U`:
- `Closed G U`: whenever all but one literal of a clause is falsified by `U`, the remaining literal is in `U`.
- `Calm G U`: no clause of `G` is falsified by `U`.
- `Cons U`: `U` contains no complementary pair.

The robustness predicate, verbatim from L_meta_9208:

```
RobS G 0 S     :=  ∃ U ⊇ S, Closed G U ∧ Calm G U ∧ Cons U
RobS G (k+1) S :=  RobS G k S ∧ ∀ m, RobS G k (S ∪ {¬m}) ∨ RobS G k (S ∪ {m})
```

## 1. Inherited robustness theory (LEAN, INH: maximedelboo, L_meta_9208, PR #14596; local generalisations in the v1.0.0 release)

| item | statement | where |
|---|---|---|
| `robS_sound` | `RobS G k S` and any list `Cs` of `k` clauses, each RUP over `G` plus the earlier ones, give a closed, calm, consistent `U ⊇ S` over `G ∪ Cs` | `inherited/SourceRobustness` |
| `no_short_completion` | `RobS F k ∅`, a run of length `≤ k` ⇒ the empty clause is not RUP over `F ∪ run` | same |
| `not_rup`, `shield` | a closed, calm `U ⊇ ¬C` refutes `IsRUP G C` | same |
| `up_dom`, `rup_dom` (and, for PHP(4,3), `Pm_transport`) | UP/RUP formula domination and strategy-level symmetry transport: **inherited** from L_meta_9208 | same |
| `rob_formula_dom`, `rob_learn`, arbitrary-bijection robustness transport (`Renaming.rob`) | robustness-level domination, learning and renaming: **local v1.0.0 additions** (Codex's generalisation and formalisation), placed after the verbatim inherited section under the same namespace; see the v1.0.0 CONTRIBUTION_HISTORY | same |
| `php54_ge8_conditional` | base robustness `RobS (PHP 5 4) 5 ∅` + catalog coverage + robustness of every catalog clause ⇒ no RUP refutation of PHP(5,4) of length ≤ 7 | `inherited/AuditReduction` (Claude's earlier mechanization of L_meta_9208's strategy) |

So robustness at depth `k` excludes RUP refutations with at most `k` learned clauses before the empty clause.

The `L_meta_9208` namespace of `SourceRobustness` is historical and is not an authorship label. Inherited `up_dom`/`rup_dom` and strategy-level symmetry must be distinguished from the local `rob_formula_dom`, `rob_learn` and arbitrary-bijection robustness transport.

**R0 (WRITTEN, AI): robustness as decision-tree depth.**

*Statement.* Call `S` *UP-refutable* if `¬ RobS G 0 S`, i.e. no superset of `S` is simultaneously closed, calm and consistent. Then `¬ RobS G k S` holds iff there is a binary decision tree of height at most `k` with these properties:
- its internal nodes query literals `m` and branch to `S ∪ P ∪ {¬m}` and `S ∪ P ∪ {m}`, where `P` is the path so far;
- every leaf state `S ∪ P` is UP-refutable in this exact sense.

*Proof:* classical induction on `k`, unfolding the definition. Negating the successor case gives either `¬RobS k S` (a shallower tree) or a literal `m` whose two extensions both fail at the predecessor depth (a root query). The converse is the same unfolding.

*Qualifications (from the independent audit).*
- "UP-refutable" means exactly `¬Rob0`. It is *not* the same as "the UP closure is inconsistent" or "some clause of `G` is falsified":
  - for `G = ∅` and `S = {p, ¬p}`, `S` is UP-refutable although no clause is falsified;
  - if `G` contains the empty clause, consistency of the closure is not enough.
- The dual of R0 is an *adaptive* Delayer strategy that survives **every** query strategy of height `≤ k`. It is not the existence of one arbitrary tree whose leaves survive.
- Finite support: the audit checked 24,576 R0 comparisons exhaustively (512 formulas on two variables, all assumption sets, depths 0–2). This supports, but does not prove, the written argument. R0 is **not** formalised.

`RobS G k S` is thus the statement that a Delayer can survive `k` adaptive queries with every leaf keeping a closed, calm, consistent extension. This is closely related to Prover–Delayer games, to backdoor trees with a UP-refutable leaf class, and to Kullmann's hardness hierarchy `r_k`. It is not identical to `r_k`, whose nested failed-literal reductions let forced assignments accumulate between queries. No formal comparison is claimed (report §14).

## 2. Default-polarity robustness and R-cores (LEAN, AI; `theory/RCores.lean`, `theory/RobDefs.lean`)

Definitions:
- `Direct G X :⇔ ∃ D ∈ G, ∀ l ∈ D, ¬l ∈ X`: X directly falsifies a clause.
- A *default set* `L` is a finite set of literals with `∀ m, m ∈ L ∨ ¬m ∈ L` (`cover`) and `∀ t ∈ L, ¬t ∉ L` (`nocomp`); it fixes one default polarity per variable.
- *Cores* are a finite family of finite subsets of `L`.

| id | Lean name | statement (informal, faithful to the Lean hypotheses) |
|---|---|---|
| D0 | `rob_of_defaults` | if every list `T` of at most `k` default literals keeps `RobS G 0 (S ∪ T)`, then `RobS G k S`. Sound, but its premise **fails** for PHP(5,4) (85 directly falsifying sets, §6). |
| F1 | `rob_forced` | if a clause `D ∈ G` contains `l` and every other literal of `D` is falsified by `X`, then `RobS G k X → RobS G k (X ∪ {l})`. |
| F2 | `forced_of_direct` | if `Direct G (X ∪ {x})` and `¬Direct G X`, then `¬x` is forced by `X` through a single clause, in the sense of F1. |
| A | `rob_defaults_direct` | Let `¬Direct G S`. Suppose every `T ⊆ L` with `|T| ≤ k` whose literals are not contradicted by `S` satisfies `Direct G (S ∪ T) ∨ RobS G 0 (S ∪ T)`. Then `RobS G k S`. |
| R | `rob_cores` | Let `S ⊆ L`, `|S| + k ≤ K`, `¬Direct G S`, with no core contained in `S`. Assume:<br>**(H1)** every `T ⊆ L`, `|T| ≤ k` gives `Direct G (S∪T)`, or a core `⊆ S∪T`, or `RobS G 0 (S∪T)`;<br>**(Esc)** for every core `B`, every `n ∈ B`, the escape root `R = (B∖{n}) ∪ {¬n}`, and every `T ⊆ L` with `|T| + |B| ≤ K` not contradicted by `R`: `Direct G (R∪T) ∨ RobS G 0 (R∪T)`.<br>Then `RobS G k S`. |
| R₀ | `rob_cores_root` | Root form: the hypotheses of R at `S = ∅`, `k = K`. Also requires `¬Direct G ∅` and non-empty cores. Concludes `RobS G K ∅`. |

**Strategy behind A and R.**

Branching on `m` at a state, the Delayer answers:
- free if `m` or `¬m` is already present;
- with the forced polarity if one polarity would directly falsify a clause (F2 then F1);
- otherwise with the default.

R adds an *escape rule*. If answering with the default `n` would complete a core `B` (so `B∖{n} ⊆ S` and `n ∉ S`), the Delayer answers `¬n` instead.

*Budget accounting* (corrected in v2.0.0-rc1; matches the Lean induction). Let the current depth be `k ≥ 1`, with `|S| + k ≤ K`, and let `D = S ∖ (B∖{n})` be the residual defaults.
- The query consumes one unit of depth, so robustness is needed at the predecessor depth `k − 1`.
- The erased core `B∖{n}` has `|B| − 1` literals and lies inside `S`, so `|D| = |S| − (|B| − 1)`.
- Hence `|D| + (k − 1) ≤ K − |B|`.
- The residual defaults `D` are charged against the budget. Lemma A is applied at depth `k − 1` with root `R ∪ D`, where `R = (B∖{n}) ∪ {¬n}`. Each of its sets `T` (`|T| ≤ k − 1`) is covered by (Esc) applied to `D ∪ T`, since `|D ∪ T| + |B| ≤ |D| + (k − 1) + |B| ≤ K`. Compatibility of `D ∪ T` with `R` follows from `nocomp` and `n ∉ S`.

Earlier versions printed `|S ∖ (B∖{n})| + k ≤ K − |B|`, which is false. A counterexample: `K = k = 1`, `S = ∅`, a singleton core and `G = ∅`, where all premises hold but `0 + 1 ≤ 0` fails. The Lean proof never used that inequality (it uses `S.card + (k+1) ≤ K`, `Finset.card_erase_add_one` and `Finset.card_union_le`). The audit found no defect in the Lean proof.

**What the theorem buys.** All hypotheses quantify over *sets* of default literals, not over order-dependent states. A finite check therefore enumerates `Σ_{j≤K} C(#vars, j)` subsets in canonical order: 21,700 for 20 variables and `K = 5`. A certificate DAG of adaptive states is not needed. Adaptivity is confined to clause-local forcing (F1/F2) and to an explicit list of cores.

**Scope and finiteness** (F05).
- *Signature.* The theorem is polymorphic in a variable type `W` with decidable equality and in a clause set `G`, which may be infinite. Clauses are finite literal sets.
- *Finite default cover.* The premises require a **finite** default set `L` with `cover`, i.e. one polarity of *every* variable. A finite `L` covering every variable forces `W` to be finite (project `L` to its variables). So R-cores is applicable, non-vacuously, exactly to formulas over a **finite variable set**. The "any type" signature is not a statement about infinite-variable CNFs.
- *Broader results.* F1 and F2 need no cover and hold for arbitrary `W` and `G`. The abstract W1 existence argument (§8) also has a broader domain.
- *Bookkeeping.* Depth bookkeeping is additive in set sizes. Escapes are one level deep: an escape root may not itself use cores. An empty core family is allowed. Cores larger than `K` are unreachable.
- *Polarity.* The mask bridge (`tools/MaskCores`) fixes the default polarity to *negative* literals; a mixed-polarity bridge is not supplied. The theorem itself allows any `L`.

**Certificate equivalence.** R-cores supplies a *different sufficient certificate condition* that establishes the same robustness obligations as the earlier explicit strategy DAGs. There is no converse: nothing shows that every explicit strategy admits a comparably small core family. Nothing here implies polynomial-size certificates in general, polynomial verification complexity, improved asymptotic RUP lower bounds, a stronger PHP(5,4) bound, or anything about P versus NP.

**R-cores are not UNSAT cores.**
- An R-core is a set of *default literals* (a partial assignment) at which the fixed default strategy fails. It is not a subset of clauses.
- It certifies nothing about satisfiability. The formula plus the core may be satisfiable, and the core need not be minimal under inclusion.
- It is paired with an escape obligation, a robustness fact about a *flipped* assignment.
- Its closest relatives are failed-literal sets and conflict-driven deviations from a phase/polarity heuristic, not MUSes or conflict clauses. The analogy is interpretive only.

## 3. Mask and enumeration layer (LEAN, AI; `tools/MaskGeneric.lean`, `tools/MaskCores.lean`)

| item | statement |
|---|---|
| `denP iv (P,N)` | literal set decoded from a positive mask and a negative mask through an index map `iv : W → ℕ` |
| `mP/mN`, `mP_testBit`, `mN_testBit` | encoding of a clause list as masks, with exact bit characterisations |
| `clauseP_sound` | a Bool check of clause masks against a witness pair `U` implies `ClauseGood` (closure + not falsified) for the decoded clause |
| `rob0_of_goods` | `S ⊆ U` (bitwise), `U` consistent (disjoint masks), every clause good ⇒ `RobS G 0 (denP iv S)` |
| `falsB_sound` | bitwise "all literals falsified" ⇒ every literal's negation is in the decoded set (direct falsification) |
| `Covered`, `covered_base`, `covered_cons`, `covered_of_enum` | `enum` (include/skip recursion over a variable list with an untrusted hint function) returning `true` ⇒ for **every** finite variable set `V` drawn from the list with `|V| ≤ k` (including `V = ∅`), the leaf predicate holds at `S ∪ ¬V`. Valid for any hint function. The list must be exhaustive for the intended statement. Repeated entries only add redundant work. |
| `denP_extend`, `denP_masks` | decoding commutes with extension and with clause masks (injective `iv`) |
| `main_of_covered`, `esc_of_covered`, `escAll_sound` | turn `Covered` facts into (H1) and (Esc) of `rob_cores` (negative default polarity) |
| `unitOne` and the propagation proposer | untrusted; they only propose witnesses |

## 4. Coverage-DAG verification (LEAN, AI on INH semantics; `tools/CovGeneric.lean`)

Inherited semantics (`inherited/CatalogCoverage`, `CoverageSemantics`, `OrbitCatalog`):
- `Sem G Cat R A` means that every non-tautological inclusion-minimal RUP clause `C` with `A ⊆ C ⊆ A ∪ (literals over R)` contains a member of `Cat`.
- Rules `sem_split`, `sem_redundant`, `sem_subhit`, `sem_leaf`, `sem_rename`.
- `semantic_catalog_cover`: the root fact `Sem G Cat (all vars) ∅` implies every non-tautological RUP clause contains a catalog clause.

| id | Lean name | statement |
|---|---|---|
| C1 | `pmA_testBit`, `pm_iv` | given a target table with `tgt[iv v] = iv (e v)`, the computed mask `pmA tgt m` has bit `iv w` iff `m` has bit `iv (e⁻¹ w)`: the bit permutation is renaming by `e` after decoding |
| C2 | `decC_act`, `remL_act` | decoding commutes with renaming, for clauses and for remaining sets |
| C3 | `sem_sub` | `Sem` is antitone in the remaining set: `R ⊆ T` and `Sem G Cat T A` ⇒ `Sem G Cat R A`. Consequence: splits may pick any variable, and remaining lists may be treated as sets. |
| C4 | `sem_splitM`, `sem_edge`, `sem_subM`, `sem_redM`, `sem_leafM` | mask-level versions of the inherited rules with Bool side conditions |
| C5 | `stepU_sound`, `runTr_sound` | UP-trace checking: if every literal of the current mask pair is `UPForces`-derivable from `X`, then a step "all other literals of a formula clause are false ⇒ add the named literal" preserves this |
| C6 | `chk_sound`, `seg_sound` | Shared-table DAG soundness. If every table entry before `j` satisfies `Sem` (`TblOK j`) and the inline record stream for entry `j` is accepted, then entry `j` satisfies `Sem`. References must point to entries `i < j`, and the transformed state must equal the stored state exactly. Chunks compose: `TblOK j → TblOK (j+c)`. |
| C7 | `cov_root`, `cov_catalog` | if the last entry is the root (empty clause, all variables) and `CovOK` holds, catalog coverage follows |
| C8 | `not_rup_of_rob0`, `denP_swap` | level-0 robustness of `¬C` refutes `IsRUP G C`; this restates the inherited argument for this study's `RobS` copy |

`CovOK sp G Cat iv L0` collects the instance obligations, proved once per instance:
- `iv` is a bijection onto `[0,n)` covering `L0`;
- every symmetry code decodes to a target table of a permutation `e` that preserves `G` and preserves `Cat` in both directions;
- catalog masks decode into `Cat`;
- UP clause masks decode to clauses of `G`;
- the leaf test implies `¬ IsRUP`.

Acyclicity is a syntactic index check, not a separate proof obligation.

**Scope of the coverage checker** (F05).
- Soundness under `CovOK` is generic.
- `CovOK` requires an exhaustive, finite variable list and an index bijection onto `[0,n)`.
- The executable encoding has fixed field widths (e.g. five-bit fields in the symmetry tables) and fixed trace fuel (16 steps). Larger instances may need a different format.
- Completeness, and representability for arbitrary `n`, are not promised. Unused high bits and duplicate encodings are handled by the decoder; no uniqueness of encodings is claimed.

The audit found no gap in these soundness boundaries:
- untrusted propagation hints cannot bypass the Boolean bridge;
- a failed lookup or malformed trace is never an assumed inference;
- forward, self, wrong-state and wrong-symmetry references are exercised by negative controls. Codex's audit proved, in separate audit files:
- `CovOK` is equivalent to a record with the original eight fields;
- the product encoding of `CovSpec` round-trips with a nine-field record.

## 5. Final assembly (LEAN, AI on INH reduction; `php54/Final.lean`)

| item | statement |
|---|---|
| `robS_iff` | this study's `RobS` copy ⇔ the release's `L_meta_9208.RobS`, at every depth (induction) |
| `reps_split` | coverage catalog `reps` = `{learnedFirst} ∪ remainingReps ∪ originals` (kernel `decide`) |
| `orbit_roots_compact` | every clause of `OrbitCatalog reps` satisfies `RobS (insert C (PHP 5 4)) 5 ∅` (inherited `orbit_rob`) |
| `php54_ge8_compact`, `PEqualNP.Outside.L_pcx_726` | `¬ ∃ ρ, IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7`: unconditional, upstream definitions |

This is a lower bound: no RUP refutation of PHP(5,4) has length at most 7. It does **not** show that 8 is the minimum. The best formal upper bound known to us is 24 (MrMaleficus, L_meta_9250).

## 6. Finite PHP(5,4) facts (NUMERIC predictions, then LEAN certificates)

Formula: PHP(5,4) with 20 variables `x_{p,h}`, bit `4p+h`. Default polarity: all negative. `K = 5`.

| formula | sets | Direct | conflicting, not excused | cores | Lean |
|---|---:|---:|---:|---|---|
| PHP(5,4) (base) | 21,700 | 85 | 0 | none | `php54_rob5_base_compact` |
| + L1, D2, D3, D4, D5 | 21,700 each | 85 | 0 | none | `rob5_L1`, `rob5_D2..D5` |
| + D8 | 21,700 | 85 | 16 | 16 of size 5 | `rob5_D8` |
| + D9 | 21,700 | 85 | 6 | 6 of size 5 | `rob5_D9` |
| + D6 / + D7 | 21,700 | 85 | 28 | 24 of size 5 + 1 of size 4 | `rob5_D6`, `rob5_D7` |

Counting conventions:
- *Sets:* `Σ_{j≤5} C(20,j) = 21,700`, including the empty set. 85 of them are directly falsifying, leaving 21,615.
- *Cores:* 72 **formula-labelled core occurrences**: 25 for D6, 25 for D7, 16 for D8, 6 for D9. These are not necessarily 72 distinct assignments across formulas; for example, the size-4 core `{¬x00, ¬x01, ¬x10, ¬x11}` occurs for both D6 and D7.
- *Escape enumerations:* 358, one per core/literal pair, i.e. the sum of the core cardinalities.
- *Escape leaves:* 510, counting all allowed extra-default choices across the 358 roots, including overlaps with root defaults.

All of these are kernel-checked. Cores are found by a deterministic procedure (`analysis/check_cores.py`), which is untrusted: Lean re-checks every escape.

The independent audit re-checked every figure in this section, including every supplied core escape, with its own literal-set unit-propagation implementation, not the package's bitmask model. It also reproduced the D6 two-polarity counterexample (N2).

## 7. Negative results and counterexamples (kept as results)

| id | status | content |
|---|---|---|
| N1 | NUMERIC | The all-negative default lemma D0 fails for PHP(5,4). 85 sets violate it: the 5 full negated rows and the 80 five-sets containing one, which are exactly the directly falsifying sets. This motivated `Direct` in Lemma A. |
| N2 | NUMERIC | Last-step flips are insufficient for D6 and D7. At `{¬x00,¬x01,¬x10,¬x11}`, both polarities of `x02` conflict, so the strategy must deviate at depth ≥ 2. Hence size-4 cores. |
| N3 | NUMERIC (historical) | No fixed default polarity with ≤ 2 positive variables satisfied the flip premise for D6/D7, in a historical search over 20 + 190 alternative polarities. The audit inspected this record but did not rerun it. It is historical numerical evidence, **not** a formally established classification. |
| N4 | WRITTEN (not formalised) | For PHP(m,n) with **m > n ≥ 2** and budget **`K ≥ n`**, no fixed default polarity satisfies D0. If some row has only negative defaults, its n negatives falsify the row clause. Otherwise every row has a positive default, so two of them share a column (pigeonhole), falsifying a collision clause; this uses `K ≥ 2`, implied by `K ≥ n ≥ 2`. Excusal by `Direct` is therefore necessary. The audit found the argument valid under these restrictions. |
| N5 | NUMERIC, caveat | An early memoised search model under-reported failures: level-0 results were not memoised. Its "all states true" output is not evidence. |
| N6 | NUMERIC | Expanding the coverage DAG into a tree costs 942,154 node visits (204,411 leaf checks); rejected. |

## 8. Written observations and conjectures

| id | status | content |
|---|---|---|
| W1 | WRITTEN + NUMERIC (not formalised) | *Leaf witness = UP closure.* Let `C` be **non-tautological** and not RUP over `G`, and let `U = {l : UPForces G ¬C l}`.<br>• **Closed:** by the unit rule.<br>• **Calm:** a falsified clause of `G` would witness `IsRUP G C`.<br>• **Consistent:** two complementary literals in `U` cannot both be assumptions, since `C` is non-tautological. So one of them was derived last by a unit rule, and that rule's clause together with the opposite literal would be falsified by `U`, contradicting calmness.<br>So `U ⊇ ¬C` is a level-0 witness. Non-tautology is necessary: for `G = ∅` and `C = {p, ¬p}`, `C` is not RUP but `¬C` is inconsistent.<br>*Domain:* this is an **existence** argument. It works for infinite variable sets and infinite `G` of finite clauses, with `U` the inductively defined least closure (the union of finite stages). No terminating algorithm or uniform stage bound follows for infinite inputs. The executable PHP proposer is finite and fuelled, and its output is checked independently.<br>*Numerics:* all 285 released leaves have such a witness after ≤ 2 rounds (208 / 73 / 4). The audit checked 448 non-RUP cases exhaustively on two variables, plus the tautological negative control. |
| W2 | CONJ | The 21,700-set enumeration could be reduced by the S5 × S4 symmetry and the same shared-table DAG, to a few hundred orbit representatives. Not measured. |
| W3 | IDEA (HUMAN + AI) | Recursive R-cores: escape roots with their own cores, giving a hierarchy between plain subset enumeration and full strategy DAGs. |
| W4 | IDEA | One framework for R-cores strategies and coverage DAGs ("verified strategy DAGs"). |
| W5 | IDEA (HUMAN) | Local repair preserving global invariants (red-black-tree analogy); layered or ladder strategy representations; partial orders and dominance. No mechanism identified. |

## 9. What is generic and what is PHP-specific

| generic (finite variable set for R-cores, the mask layer and the coverage checker; arbitrary `W`, `G` for F1/F2) | PHP(5,4)-specific |
|---|---|
| F1, F2, D0, A, R, R₀ | index map `iv54 (p,h) = 4p+h`, row table, shifted-mask collision check (`coll_good`) |
| mask decoding, witness checking, `Covered` enumeration, (H1)/(Esc) bridges, assuming negative defaults | the untrusted unit-propagation proposer and the cores list |
| UP-trace checking, `sem_sub`, mask-level `Sem` rules, shared-table DAG soundness, `CovSpec`/`CovOK` interface | symmetry tables: 90 pigeon and 24 hole codes holding `4·fp(p)`, the `ok54` instance proof |
| `robS_iff` (two copies of the same definition) | catalog, `reps_split`, generated certificate data |
