# Experimental record

A sanitized record of every significant experiment of the compression study (2026-12-02 to 2026-12-03 UTC), including failures. The machine-readable table of all 111 historical bounded Lean runs is [`experiments/runs.json`](../experiments/runs.json). Their original classifications are 76 passed, 18 failed, 16 stopped at the working-set limit, 1 `exit_0`. The independent audit matched every row against the raw records.

Later verification stages are listed at the end and in [VERIFICATION.md](VERIFICATION.md):
- Codex's independent audit of the release package (2026-12-04);
- the v2.0.0-rc1 remediation runs (2026-12-04/05).

They are new executions and do not replace any historical run.

## Environment and method

- **Hardware and OS:** one desktop, 16 GB RAM, Windows 10. Free memory varied between about 1.9 and 7.7 GB during runs; other applications were running.
- **Software:** Lean 4.36.0, Mathlib `fc4f59e5…` (prebuilt, not rebuilt). Upstream definitions are from PequalNP at the pinned base `78dff053…`. In Step 4 the 94 definition modules were rebuilt from source: 259.8 s in total, peak 1,489 MiB.
- **Runner:** one Lean process at a time, `--threads=2`, `-M 3072`. A working-set cap stops a run: 2,304 MiB by default, 2,900 MiB where stated. The run also stops if host free memory falls below 400 MiB (500 MiB for Codex's audit) or at a timeout, and it refuses to start below 1,400 MiB free.
- **Reporting:**
  - *Elapsed* is wall-clock time for the whole `lean` process: import, elaboration and kernel checking.
  - Importing Mathlib plus the definitions alone takes about 5 s and 1.75 GiB. *Kernel cost* is estimated as elapsed minus about 5 s.
  - *Peak* is the process's peak working set.
- **Kinds of measurement, not to be compared with each other:**
  - Lean source size in bytes;
  - certificate size in decimal digits;
  - mathematical proof length, i.e. RUP run length, which is the subject of the theorem and is not affected by any of this work;
  - compilation (elaboration + kernel) time;
  - `leanchecker` replay time (kernel only, over an already-compiled module);
  - the authoritative upstream checker, which was not measured to completion.

## Baselines

| artifact | size | verification |
|---|---|---|
| v1.0.0 release, modular | 245 Lean modules | historical modular rebuild ≈ 4,613 s (≈ 77 min), taken from release records |
| Codex's conservative single-file consolidation | 19,028,844 B; 41,059 declarations; 161,489 `by decide +kernel` | refused by the upstream guard for size (limit 524,288 B); never compiled |
| E1 size breakdown of that file (`analysis/size_breakdown.py`) | robustness DAG node proofs 55.4 %, assumption/witness data 22.4 %, coverage `Sem` nodes 12.0 %, coverage clause/list data 8.9 % | per family (LF-normalised bytes of the frozen v1.0.0 module families; physical sizes are slightly larger, see [size conventions](#size-comparisons-under-explicit-conventions)): D6 4.04 MB, D7 3.41 MB, coverage 2.94 MB, D8 1.70 MB, D2 0.98 MB, D3 0.77 MB, D9 0.59 MB, L1 0.56 MB, D4 0.53 MB, D5 0.46 MB, base 0.22 MB |

## Step 0: prototypes (E2)

| experiment | result | finding |
|---|---|---|
| v1 generic library (`CompactLib`): default-literal lemma, list-indexed witness checker | compiled on the 3rd attempt (first: notation clash with Mathlib; second: missing `DecidableEq`) | — |
| v1 depth probes `Probe0`, `ProbeK1..K3` | depth ≤ 1 passed; depth 2 (211 leaves) and 3 **stopped at 2,304 MiB** | ≈ 30 ms and ≈ 5 MiB kernel cache per leaf |
| v2 pair-mask library (`CompactLib2`), probes `P2E1..3`, `P2X2` | depth 2 passed (13 s, 2.4 GiB); depth 3 (1,351 leaves) **stopped at 2,900 MiB** | ≈ 34 ms and ≈ 3 MiB per leaf; 9 extra clauses cost < 5 %. Extrapolated full enumeration ≈ 740 s and tens of GiB: **not viable** |
| `BenchNone/Prim/Notation`: 20,000-step loops | 5.2 / 6.0 / 6.8 s | primitive `Nat` operations ≈ 2× faster and ≈ 5× lighter than typeclass notation |
| `RCores`: Lemma R-cores in Lean | **passed on the first attempt**, 5.8 s | — |

## Python numerical experiments (E3)

- `simulate_fast.py`, `check_lemma_r.py`, `check_lemma_r3.py`, `check_cores.py` and `search_sigma.py` produced the numbers in MATHEMATICAL_RESULTS §6–7.
- `rob_model.py` under-reported failures, because level-0 results were not memoised. Its output is not evidence.
- `coverage_dfs.py` is an unsymmetrised coverage enumeration estimate, capped at 300,000 nodes, with a 900-second timeout. **The proposed tool call was interrupted.** Its tool-result record states explicitly that it was stopped while running, without a permission prompt, and that it may have run in part or in full. The reviewed evidence does not establish how much computation completed, and there is no usable search result. The researcher's subsequent brief directed reuse of the released symmetric DAG and no additional search budget without quantitative justification.
  - *Correction history.* The research log of the time said "aborted". The v1.1.0-rc1 preparation package then stated that the run was declined at a permission prompt and never executed; that was wrong. Codex's audit found the contradicting tool record (its own first reading had also missed it). The account above replaces both. The original log and the earlier package are preserved unchanged.

## Coverage encoding design (E4)

Read-only parse of the released DAG: 5,378 nodes, 726 permutation pairs.
- Fixed-width packing: 593,550 bits (178,677 digits).
- Full tree expansion: 942,154 visits, rejected.
- Hybrid preorder: 272,974 bits (82,174 digits); the implementation later reached 74,458 digits.

## Step 1: base robustness (E5)

| run | status | elapsed | peak |
|---|---|---:|---:|
| `MaskGeneric` | passed, first attempt | 5.4 s | 1,778 MiB |
| `PHPFast` | failed (simp expanded `List.ofFn`; `decide` on a free variable), then passed | 7.4 s | 1,807 MiB |
| `FastK1/K2/K3`, depth 1/2/3 in one declaration | passed | 4.6 / 5.2 / 7.6 s | ≤ 2,039 MiB |
| `PHPBase`: 19 chunks ≤ 1,941 leaves + 18 combination steps | **passed** three times | 52.6 / 63.6 / 53.8 s | 2,211 MiB |
| `ControlsBase` (1 positive, 4 negative) | exactly 4 errors at the negatives | 5.2 s | — |

Per-leaf cost was ≈ 2 ms and ≈ 0.18 MiB, compared with ≈ 34 ms / 3 MiB for v2. The PHP-specific shifted-mask collision check (`coll_good`) made this possible.

## Step 2: nine catalog representatives (E6)

| run | status | elapsed | peak |
|---|---|---:|---:|
| `MaskCores` | passed, first attempt | 6.0 s | 1,766 MiB |
| `PHPCat` | failed (unknown Mathlib lemma name), then passed | 5.8 s | 1,772 MiB |
| `CatProbeK3`: depth 3, nine formulas, one declaration | passed | 11.4 s | 2,251 MiB |
| `PHPCatMain`: 39 chunks + 38 steps + 9 escape checks | **passed** three times | 105.1 / 104.1 / 87.3 s | 2,256 MiB |
| `ControlsCat` (1 positive, 3 negative) | exactly 3 errors | 5.4 s | — |

Per-leaf cost was ≈ 5 ms and ≈ 0.36 MiB with all nine extra clauses checked in the same leaves.

## Step 3: coverage verifier (E7). The v1 failure is a result.

| run | status | elapsed | peak |
|---|---|---:|---:|
| inherited support modules (6) | passed unchanged | 4.8–6.8 s | ≤ 1,820 MiB |
| `CovGeneric` v1 | 3 failed attempts (API/elaboration issues), then passed | 6.2 s | 1,806 MiB |
| `CovProbe` v1, chunk of 599 records | **stopped at 2,304 MiB** | 9.9 s | 2,330 MiB |
| `CovProbe` v1, chunks of 100/300/449 | passed | 6.4–7.8 s | ≤ 2,026 MiB |
| `CovMain` v1, 23 chunks ≤ 250 records | **stopped** | 11.7 s | 2,329 MiB |
| `CovProbe` v1, first 2/4/6 chunks; chunks 1/2/3 alone | passed only for ≤ 2 chunks and chunk 1; others **stopped** | — | ≤ 2,333 MiB |
| `BenchPerm`: 1,000 × (lookup + target list + 3 permutations) | **stopped** | 8.9 s | 2,331 MiB |
| `BenchLookup`: 1,000 lookups at indices 500–900 of a 1,005-entry list | **stopped** | 8.1 s | 2,324 MiB |
| `CovGeneric` v2: blocked table, early-exit permutation | passed | 6.0 s | 1,807 MiB |
| `CovPHP` v2: `4·fp(p)` codes, explicit targets | 1 failed, then passed | 5.8 s | 1,791 MiB |
| `CovProbe` v2, chunk 2 alone (failed under v1) | **passed** | 8.2 s | 1,949 MiB |
| `CovMain` v2: 11 chunks ≤ 500 records | **passed** twice | 41.7 / 41.5 s | 2,211 / 2,215 MiB |
| `ControlsCov`: 6 labelled positive controls (plus the supporting theorem `covOKBad`, historically counted as a seventh positive), 19 negative | exactly 19 errors at the negatives | 6.6 s | — |

**Diagnosis (inferred from measurements, not established).**
- The kernel's per-declaration caches grew ≈ 0.5–1 KB per reduction step; `BenchLookup` reached ≈ 7·10⁵ list steps and more than 480 MiB.
- v1 spent up to ≈ 1,000 steps per shared-node lookup and ≈ 700 per symmetry edge.
- v2 bounded lookups to ≤ 64 steps, exited permutations early, and avoided `div`/`mod` in the symmetry tables. That cut per-record cache ≈ 4×.

Raising the memory cap was not needed and was not done. v1 is preserved in `lean/experiments/v1-linear-table/`.

## Step 4: integration (E8)

| run | status | elapsed | peak |
|---|---|---:|---:|
| plain-definition `CovSpec`/`CovOK` (compliance), `CovMain` unchanged | passed | 6.2 / 5.6 / 35.5 s | ≤ 2,215 MiB |
| import probes: umbrella `PEqualNP.Defs` vs `SearchRUP` only | passed | 122.6 s cold / 3.6 s | 1,775 / 1,727 MiB |
| single file, 240,440 B, cap 2,304 | **stopped at cap**: elaboration state accumulates across one file | 15.9 s | 2,317 MiB |
| single file, cap 2,900 (Step 1–2 precedent; import baseline measured unchanged) | **passed** | 137.7 s | 2,612 MiB |
| single file, `.olean` deleted first | **passed** | 156.6 s | 2,608 MiB |
| `leanchecker` replay of the candidate module | exit 0 | 215.4 s | 1,881 MiB |
| unmodified upstream `CheckLemma` (`lean --run`), cap 5,000 | **stopped, no verdict**; host free fell to 572 MiB | 241.8 s | 5,055 MiB |
| one-line local variant (`statementLibrary := Mathlib.Tactic`), cap 3,500 | **stopped**; approximation only | 17.1 s | 3,508 MiB |
| audits (final statement, fidelity, hashes, names, closure walk) | passed | ≈ 4.4 s each | ≤ 1,795 MiB |
| integrated controls | 4 / 3 / 19 errors exactly at the negatives | ≈ 4.5 s | — |

## Independent reproduction (Codex's first audit, of the submission, 2026-12-03)

These are separate executions by another AI system using its own scripts, outputs and freshly compiled definitions. It is not human peer review.
- Candidate compile: 151.613 s, peak 2,608.7 MiB.
- `leanchecker` replay: 145.315 s, peak 1,881.0 MiB.
- Assembly and four generators: byte-identical.
- Closure walk: 7,282 constants under the final theorem; 7,369 for all safe declarations; only the three standard axioms.
- Fidelity: 115 types and 29 bodies identical.
- Equivalence proofs for the `CovSpec`/`CovOK` representations and the finite sets.
- 26 negative controls rejected for the intended reason; 8 positive controls pass in clean modules (1 base + 1 catalog + 6 coverage).
- Corrected the structural-hash count to **435/441**, not 434. The extra mismatch reported in Step 4 was a newline artifact of the comparison.
- The full authoritative checker was not attempted: known memory limits.

The two Step-4 `leanchecker` timings (215 s vs 145 s) differ by run conditions. They are not a property of the proof.

## Lessons (labelled)

1. **NUMERIC.** On this toolchain, kernel memory per declaration scales with reduction steps. Chunking is compositional and was always sufficient.
2. **NUMERIC.** Data-structure choices that look irrelevant on paper (linear vs blocked lookup, early exit, avoiding `div`/`mod`) decided feasibility.
3. **WRITTEN.** Moving adaptivity out of the certificate into a theorem (R-cores) turned a DAG of explicit states into a canonical set enumeration with a short exception list. Most of the robustness source reduction came from this change: 13,347,397 → 89,550 physical bytes, including the new generic theory. Earlier documents wrote "13.25 MB → 81 KB", which compared LF-normalised old bytes with a comment-stripped new count; see the conventions below.
4. **NUMERIC.** Storing state only at shared nodes and recomputing leaf witnesses kept every released DAG node and symmetry reduction. The coverage side became 131,172 physical bytes (verifier + instance + certificate; 129,433 B before the Step-4 compliance change), versus 2,988,113 physical bytes released, about 4.4 %.
5. **Process.** Every failed run was kept with its log; no cap was raised without a measured justification.

## Size comparisons under explicit conventions

Computed by [`analysis/size_conventions.py`](../analysis/size_conventions.py) → [`size_conventions.json`](../analysis/size_conventions.json). All figures were independently established by the audit.

*Physical* means bytes on disk. *LF* means the same text with CRLF replaced by LF.

| quantity | scope | physical | LF |
|---|---|---:|---:|
| old robustness | ten generated v1.0.0 families (base, L1, D2–D9; 174 files); strategy DAG proofs and witness data, inherited theory excluded | 13,347,397 | 13,248,262 |
| new robustness, PHP-specific | `PHPFast`, `PHPCat`, generated `PHPBase`, `PHPCatMain` | 52,561 | 51,463 |
| new robustness, with generic theory | the above + `RobDefs`, `RCores`, `MaskGeneric`, `MaskCores` (36,989 / 36,915) | 89,550 | 88,378 |
| old coverage | `KernelCoverage*` (45 files): per-node Lean terms | 2,988,113 | 2,936,990 |
| new coverage | `CovGeneric` (verifier) + `CovPHP` (instance) + generated `CovMain` (certificate) | 131,172 | 130,281 |
| new coverage certificate source only | generated `CovMain` | 88,957 | 88,066 |
| coverage numeric encoding | decimal digits of records (60,313) + table (14,145); no punctuation, verifier, symmetry tables or scaffolding | 74,458 digits | — |
| earlier integrated consolidation | single file (not distributed) | 19,028,844 | 19,028,844 |
| integrated submission | `submission/L_pcx_726.lean` (445 of 549 declarations) | 240,440 | 240,440 |

Ratios with **matching** conventions (old / new):
- robustness:
  - ≈ 149× (149.05 physical, 149.90 LF) including the new generic theory;
  - ≈ 254× (253.94 physical, 257.43 LF) for PHP-specific sources only;
- coverage:
  - ≈ 22.8× (22.78 physical, 22.54 LF) including verifier and instance;
  - ≈ 33.6× for the generated certificate source alone;
- integrated file: 79.14×.

The scopes differ in what they include. The old families rely on inherited theory, which is excluded on both sides, while the new figures with generic theory include new theory and checkers. The historical comment-stripped count of the new robustness sources, 80,624 B (the origin of "81 KB"), is not used in any ratio; its exact stripping procedure was not re-established.

These are source-text comparisons. They are not reductions of RUP refutation length, of mathematical proof length, or of any asymptotic quantity.

## Later verification stages

### Codex's independent audit of the release package (2026-12-04 UTC)

A fresh bounded build of the package layout passed:
- 23 library and audit modules;
- 108 axiom reports, each matched by name;
- 26 intended `decide` rejections, each matched by reason;
- 8 positive controls passing in clean modules.

The audit also:
- regenerated the five generated artifacts and assembled the submission (normal and `python -O`) byte-for-byte;
- independently checked the PHP default and escape conditions with a literal-set unit-propagation implementation;
- ran a Nanoda replay of the generic and PHP results (see [VERIFICATION.md](VERIFICATION.md)).

Its 26-module build took 289.65 s in total, with a maximum peak of 2,253.8 MiB.

### v2.0.0-rc1 remediation runs (2026-12-04/05 UTC)

| run | result | time | peak |
|---|---|---:|---:|
| harness regression tests (`tools/tests/test_harness.py`, no Lean) | 45 passed | 1.2 s | — |
| real-compiler fixture tests (`tools/tests/test_lean_fixtures.py`, core Lean only) | 10 passed | 4.9 s total | < 1 GiB |
| fresh bounded build of this candidate with the corrected harness, 29 modules | **29/29 as expected**: 108 + 8 axiom reports, 26 negatives verified by location, category and proposition | 464.4 s total (`SourceRobustness` 158.9 s with a cold file cache); min host free 1,983 MiB | 2,256 MiB |
| end-to-end adversarial: `ControlsBase.neg2` replaced by an unknown identifier (scratch copy) | rejected: `unexpected error … Unknown identifier`, `neg2: expected rejection diagnostic missing` | 4.8 s | 1,739 MiB |
| end-to-end adversarial: `AuditLibrary` log truncated to 1 of 33 reports (`tools/check_logs.py`) | rejected: 32 missing reports | — | — |
| Nanoda reproduction recipe, R-cores scope only: re-export + check | export byte-identical to the audit's (SHA-256 `856146ba…`); 4,585 declarations, no errors | 4.6 s + 1.2 s | — |

The `.olean` files of the fresh build are not all byte-identical to those of the audit's build: 12 of 23 are identical. The exported kernel declarations of the R-cores scope are identical. Byte identity of `.olean` files is not used as a reproducibility criterion.
