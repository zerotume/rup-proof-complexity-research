# Reusable verified tools

This lists the computational components that can be reused apart from the PHP(5,4) application. For each one it gives what it checks, the soundness theorem, its preconditions, and how it fails. Status and origin labels are as in [MATHEMATICAL_RESULTS.md](MATHEMATICAL_RESULTS.md).

The design principle throughout is **untrusted proposer, trusted checker**. Python generators and Lean "hint" functions propose data. Kernel-evaluated Bool checks accept or reject it, and soundness theorems connect acceptance to the mathematical statement. *Inside a verified checker*, a wrong proposal can only make a check return `false` or `none`; the generators' correctness is never a premise of the theorem. This guarantee does not extend to the surrounding engineering tools (assembler, build harness, log interpretation, reporting). They can select the wrong statement, omit a step or report success wrongly; see [TRUSTED_BASE.md](TRUSTED_BASE.md) §2. This pattern is established (verified DRAT/LRAT checkers, proof by reflection); it is applied here, not invented.

**Applicability.** "Generic" below means: stated for an arbitrary variable type `W` with decidable equality and an arbitrary clause set `G`, under the stated premises. Instantiating R-cores, the mask bridge or the coverage checker non-vacuously needs a **finite** variable set: a finite default cover, an injective index map, and, for coverage, an exhaustive variable list with an index bijection onto `[0,n)`. The current encodings also have fixed field widths and trace fuel. Soundness is generic under these premises. Completeness and representability for arbitrary instance sizes are not claimed.

## T1. Literal-set bitmasks — `lean/tools/MaskGeneric.lean` (LEAN, AI; generic)

- **Representation.** A literal set over `W` is a pair of natural numbers `(P, N)`. Bit `iv v` of `P` means `(v, true)` and bit `iv v` of `N` means `(v, false)`. The index map `iv : W → ℕ` must be injective for decoding lemmas (`denP_extend`, `denP_masks`). For the coverage layer it must also be onto `[0, n)` and cover a listed universe `L0`.
- **Operations** on primitive `Nat` operations (`Nat.land`, `Nat.lor`, `Nat.xor`, shifts), which the Lean kernel evaluates with GMP acceleration:
  - subset `bsub`, disjointness `bdisj`, non-zero `bnz`;
  - free literals `freeM`;
  - "at least two bits" `x &&& (x-1) ≠ 0`.
- **Invariants and checks.**
  - Consistency: `bdisj P N`.
  - A clause is *good* for a witness `U` (closed under it and not falsified) via `clauseP`, proved by `clauseP_sound`.
  - Level-0 robustness from a witness: `rob0_of_goods`.
  - Direct falsification: `falsB`, proved by `falsB_sound`.
- **Enumeration.** `enum leaf step L k S H` visits every choice of at most `k` variables from `L` (include/skip recursion). An untrusted `step` updates the hint `H` (for example, a proposed witness). `covered_of_enum` proves that acceptance implies `Covered`: the leaf predicate holds at `S` extended by **every** subset of size ≤ `k`, including the empty one. Chunks combine with `covered_cons`, so one enumeration can be split into many kernel declarations.

## T2. R-cores bridge — `lean/tools/MaskCores.lean` (LEAN, AI; generic with negative default polarity)

`main_of_covered` and `esc_of_covered` turn `Covered` enumerations into hypotheses (H1) and (Esc) of `rob_cores_root`. `escAllB`/`escAll_sound` check all escapes with one Bool function. `unitOne` is an untrusted one-clause propagation helper. To instantiate it for another CNF, supply:
- the clause list;
- the leaf test, built from `clauseP`/`falsB` or a faster specialised check;
- an index map and its injectivity proof;
- a core list, which is untrusted but must make the escapes pass.

## T3. Unit-propagation trace checking — `lean/tools/CovGeneric.lean` (LEAN, AI; generic)

- **Representation.** Formula clauses are stored as mask pairs in a list `GLm`. A trace is a natural number in base 4096. Each digit is `step + 1`, with `step = 64·clauseIndex + 32·sign + bit`, meaning "clause `clauseIndex` forces literal (`bit`, `sign`)".
- **Check.** `stepU` requires the named literal to occur in the clause and every other literal of the clause to be false under the current pair `U`; it then adds the literal. `runTr f x U` applies steps until the digits are exhausted, with fuel `f`.
- **Soundness.** `stepU_sound` and `runTr_sound`, assuming `CovOK.hGL`, i.e. every `GLm` entry decodes to a clause of `G`. If every literal of `U` is `UPForces G X`-derivable, so is every literal of the result. The connection to upstream semantics is exactly `UPForces`, the same relation that defines `IsRUP`.
- **Failure conditions.**
  - Out-of-range clause index: `none`.
  - Literal not in the clause, or another literal not yet false: `none`.
  - Fuel exhausted with digits left: `none`.

## T4. Generic coverage verifier — `lean/tools/CovGeneric.lean` (LEAN, AI on inherited `Sem`; generic)

**Interface.** `CovSpec` is a plain product type with nine fields:
- `n`, the number of variables;
- the radices `SR`, `TR`, `CR` used to decode records;
- `sym : ℕ → Option (List ℕ)`, symmetry code to target table;
- `catM`, catalog masks;
- `GLm`, UP clause masks;
- `leafB`, the leaf test;
- `tbl`, the shared-state table stored in blocks of 32.

Accessors `CovSpec.n`, … `CovSpec.tbl` project the fields.

**Obligations.** `CovOK sp G Cat iv L0` is a plain conjunction, proved once per instance:
- `iv` covers `L0`, is injective, maps below `n` and onto `[0,n)`;
- each symmetry code yields a target table of a permutation `e` with `Renaming.formula e G = G`, and `Cat` is closed under `e` and `e⁻¹`;
- catalog masks decode into `Cat`;
- `GLm` masks decode to clauses of `G`;
- `leafB A = true → ¬ IsRUP G (decode A)`.

**Records.** Each entry of `tbl` starts a record stream in DFS preorder. The record kind is `r mod 4`:

| kind | content | check |
|---|---|---|
| split | variable, three edges (skip, negative, positive); each edge = symmetry code + "inline" flag or a table index | child state reconstructed by `actS` (bit permutation); inline child checked recursively; referenced child must have index `< j` and stored state equal to the reconstructed one (`eqS`) |
| catalog hit | catalog index + symmetry code | `bsub` of the permuted catalog clause into the state |
| redundant | literal + UP trace | `runTr` derives the literal's negation from the rest |
| leaf | — | remaining set empty, and `leafB` |

**Soundness.**
- `chk_sound`, `edgeC_sound`, `seg_sound`: `TblOK j` and an accepted segment give `TblOK (j+c)`.
- `cov_root`, `cov_catalog`: the root entry gives catalog coverage via the inherited `semantic_catalog_cover`.

**Why accepted certificates are sound.** Each record kind is the mask image of an inherited `Sem` rule. Symmetry edges are justified by `sem_rename` with a permutation that `CovOK` proves to preserve `G` and `Cat`. A shared reference only cites a fact already established for a strictly earlier entry, so circular justification is impossible. Recursion is on explicit fuel. Termination is therefore structural, and exhausting the fuel only rejects.

**Representation history.**
- The Step-3 version used `structure CovSpec` and `structure CovOK`.
- For upstream compliance they became the product type and conjunction above. The certificate text and kernel behaviour are unchanged.
- Codex's independent audit compiled kernel-checked equivalences in separate audit modules not distributed here: `CovOK ↔ LegacyCovOK` (the record), and both round trips between `CovSpec` and the nine-field record.

## T5. Hybrid DAG certificate encoding — `analysis/gen_cov.py`, `lean/php54/CovMain.lean` (NUMERIC + LEAN, AI)

The released coverage proof is a DAG of 5,378 `Sem` nodes:

| node kind | count |
|---|---:|
| split | 2,411 |
| catalog hit | 1,873 |
| redundant | 809 |
| leaf | 285 |

There are 726 distinct permutation pairs. The encoding:
- stores a state only for the 1,004 nodes with in-degree ≥ 2, plus the root (1,005 table entries);
- inlines the 4,373 single-parent nodes in DFS preorder and reconstructs their states from the parent state and the edge symmetry;
- recomputes leaf witnesses with the trusted `rob0F` from an untrusted propagation proposal;
- keeps UP traces as base-4096 step lists.

Result: 74,458 decimal digits, 60,313 for records and 14,145 for the table, in 11 kernel declarations of ≤ 500 records.

Alternatives investigated:
- fixed-width records with a state per node: 178,677 digits;
- full tree expansion: 942,154 node visits, rejected;
- the released explicit per-node Lean terms: about 2.94 MB.

## T6. Kernel-aware implementation rules (NUMERIC, this machine; see EXPERIMENTS.md)

- Within one declaration the Lean 4.36 kernel's caches grew by about 0.5–1 KB per reduction step. They are released between declarations. The binding budget is reduction steps *per declaration*, so split large checks into chunks (`covered_cons`, `seg_sound`).
- Primitive `Nat` operations (`Nat.land`, …) were about 2× faster and about 5× lighter than typeclass notation in a 20,000-step loop.
- Never index long linear lists inside `decide +kernel`. A blocked table (32-entry blocks) bounds a lookup to ≤ 64 steps.
- Early-exit bit permutations, and precomputed `4·fp(p)` fields that avoid `div`/`mod`, cut per-record cache by about 4× together.
- In a single-file build the elaboration state accumulates across the file: 2.6 GB peak versus 2.2 GB for the largest module of the modular build. Budget for it.

These are measurements on one machine with one Lean version, not established facts about the Lean kernel in general.

## T7. Deterministic tooling

| tool | purpose | verified reproduction |
|---|---|---|
| `analysis/gen_phpbase.py` | base enumeration chunks → `PHPBase.lean` | byte-identical, SHA-256 `ce4750…` |
| `analysis/gen_phpcat.py` | catalog enumeration + escapes → `PHPCatMain.lean` | byte-identical `61ee1a…` |
| `analysis/cov_extract.py` | read-only parse of the released DAG → `cov_nodes.json` | byte-identical `0e26c8…` |
| `analysis/gen_cov.py` | hybrid certificate → `CovMain.lean` | byte-identical `ec2c79…` |
| `analysis/gen_cov_controls.py` | 6 labelled positive controls + supporting theorem `covOKBad` + 19 negative coverage controls → `ControlsCov.lean` | byte-identical `dd31fe…` |
| `tools/derive_positive_controls.py` | positive-only control modules `Controls{Base,Cat,Cov}Positive.lean` (1 + 1 + 6 controls, with axiom reports) | `--check` mode; byte-identical |
| `tools/assemble.py` | single-file submission candidate | byte-identical `5d320dfb…` |
| `tools/build.py`, `tools/logcheck.py`, `tools/expected_results.json` | bounded sequential build; strict log interpretation against an explicit, source-hash-bound expectation file | regression tests `tools/tests/`; see docs/REPRODUCTION.md |
| `tools/check_logs.py` | re-validate the logs of an existing build | — |
| `tools/verify_manifest.py` | package integrity (duplicates, unsafe paths, unlisted files) | regression tests |

Generated files have Windows (CRLF) line endings because they were written on Windows. On other systems the generators write LF, so raw byte-identical regeneration on Linux is **not** expected and has not been tested; compare after normalising line endings. `.gitattributes` disables line-ending conversion so the published hashes stay valid.
