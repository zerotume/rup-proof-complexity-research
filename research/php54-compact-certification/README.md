# Compact kernel-verified RUP certification

**Default-polarity strategies, escape cores and hybrid DAG encoding: a case study in formal proof compression using PHP(5,4).**

> Research release following the archive *A Lean-Certified Lower Bound of Eight for Minimum-Length RUP Refutations of PHP(5,4)* (v1.0.0, unchanged). **Release v2.0.0.** It was prepared from release candidate v2.0.0-rc2 after an independent AI audit, a targeted AI re-audit and a final independent AI review, which found no remaining mandatory correction (**PASS**, 2026-12-06; [summary](docs/FINAL_REVIEW_SUMMARY.md)). **Not peer-reviewed.** The submitted single-file proof was **accepted by the PequalNP project's authoritative checker** (checker exit 0, 2026-12-04); the pull request is not merged, and acceptance does not cover this release's prose, generic results or novelty (see [Verification status](#verification-status-summary)). Intended location: `research/php54-compact-certification/`. The major version marks a research-methodological milestone, not a software API change.

## What this is

Research archive v1.0.0 proved in Lean that no reverse-unit-propagation (RUP) refutation of PHP(5,4) has length ≤ 7. It did so with 245 modules of explicit certificates. Consolidated into one file that came to 19,028,844 bytes, against a 524,288-byte limit for the PequalNP project.

This study re-certified **the same theorem** in a single 240,440-byte file, 79.14 times smaller than that consolidation. The file is checked by the Lean 4 kernel with only `propext`, `Classical.choice` and `Quot.sound`. The full modular theorem was also replayed by the independent checker Nanoda. The package preserves the research behind that result as a modular, reusable development:

- **Lemma R-cores** (`lean/theory/RCores.lean`). A sufficient condition for depth-k robustness: a fixed default polarity, clause-local forcing, and a short list of exceptional literal sets ("cores") with checked escapes. Explicit adaptive strategy certificates become a canonical enumeration of literal sets.
  - It is stated for any clause set over a variable type with decidable equality.
  - Its finite default cover makes it applicable to formulas over a **finite** variable set.
  - It is a different sufficient certificate condition, not a converse: nothing shows that every strategy has a small core family.
- **Verified tools** (`lean/tools/`):
  - bitmask witness checking and chunked set enumeration;
  - unit-propagation trace checking;
  - a generic verifier for symmetry-reduced coverage DAGs with strictly backward shared-state references.
- **The PHP(5,4) application** (`lean/php54/`): the base and nine catalog robustness proofs, the hybrid encoding of the released 5,378-node coverage DAG, and the final theorem.
- **Experiments**, including failures: a linear-table verifier that exhausted kernel memory, and measurements of kernel cost per reduction step (`docs/EXPERIMENTS.md`, `experiments/runs.json`).

The theorem is a **lower bound**; it does not show that eight is the minimum. The size figures are Lean source sizes for this case study, with explicit conventions in [docs/EXPERIMENTS.md](docs/EXPERIMENTS.md#size-comparisons-under-explicit-conventions):
- robustness: 13,347,397 → 89,550 physical bytes, about 149× including the new generic theory;
- coverage: 2,988,113 → 131,172 physical bytes, about 22.8×;
- integrated file: about 79×.

They are not statements about proof length in any proof system.

## Start here

| document | content |
|---|---|
| [report/report.pdf](report/report.pdf) | technical report: theory, tools, application, experiments, related work, provenance (LaTeX source alongside) |
| [docs/MATHEMATICAL_RESULTS.md](docs/MATHEMATICAL_RESULTS.md) | every mathematical statement with status (Lean / written / numeric / conjecture) and origin |
| [docs/REUSABLE_TOOLS.md](docs/REUSABLE_TOOLS.md) | verified components, interfaces, soundness theorems, failure modes |
| [docs/REPRODUCTION.md](docs/REPRODUCTION.md) | pinned environment, bounded build, regeneration, reassembly |
| [docs/VERIFICATION.md](docs/VERIFICATION.md) | verification stages: author system, independent audit (incl. Nanoda), remediation, targeted re-audit and final corrections, final independent review; upstream status |
| [docs/FINAL_REVIEW_SUMMARY.md](docs/FINAL_REVIEW_SUMMARY.md) | sanitised summary of the final independent review of v2.0.0-rc2 (PASS) |
| [docs/TRUSTED_BASE.md](docs/TRUSTED_BASE.md) | what is trusted, and what each kind of tool error can do |
| [docs/DEPENDENCY_MAP.md](docs/DEPENDENCY_MAP.md) | module graph and independent reuse |
| [docs/EXPERIMENTS.md](docs/EXPERIMENTS.md) | experimental record, including failed approaches |
| [ATTRIBUTION.md](ATTRIBUTION.md), [NOTICE.md](NOTICE.md) | provenance; licensing scopes |
| [RELEASE_NOTES.md](RELEASE_NOTES.md) | v2.0.0; history of the release candidates rc1 and rc2 and the audit, re-audit and final-review findings |
| [submission/](submission/) | the exact single-file artifact submitted upstream |

## Layout

```
lean/inherited/    seven v1.0.0 modules, byte-identical (robustness theory, coverage semantics, reduction)
lean/theory/       RobDefs (L_meta_9208 definitions), RCores (Lemma R-cores)
lean/tools/        MaskGeneric, MaskCores, CovGeneric     (generic, no PHP content)
lean/php54/        PHPFast, PHPCat, CovPHP, generated PHPBase / PHPCatMain / CovMain, Final
lean/tests/        audits (axiom reports), negative controls, derived positive-only control modules
lean/experiments/  historical prototypes, benchmarks and the failed v1 verifier (not built by default)
analysis/          deterministic generators, extractors, numerical studies, their JSON data
tools/             build.py + logcheck.py + expected_results.json (bounded build, strict checks), check_logs.py,
                   derive_positive_controls.py, assemble.py, verify_manifest.py, tests/ (regression tests)
verification/      machine-readable verification evidence (audit log validation, Nanoda records, remediation runs)
submission/        L_pcx_726.lean, its posted statement and declaration closure
report/            report.tex, report.pdf
```

## Quick check

```
python -B tools/verify_manifest.py                                   # integrity
python -B -m unittest discover -s tools/tests                        # harness regression tests (no Lean)
python -B tools/build.py --upstream-lean <pequalnp-proofs>/lean --out <new dir>   # needs the pinned upstream; see docs/REPRODUCTION.md
```

Environment: Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; PequalNP base `78dff053e9b53225ed8566c6a89ad8d5814d41af`.

## Verification status (summary)

| check | result |
|---|---|
| modular development, fresh build with the corrected harness (29 modules) | 29/29 as expected: 108 library/audit + 8 positive-control axiom reports, all standard; 26 negative controls rejected for the intended reason (location, category, proposition) |
| same, independent audit and re-audit (Codex) | 23 library/audit modules passed; 108/108 reports and 26/26 rejections independently validated; 8 isolated positives; selective re-build of the 6 control modules as expected |
| log checker (rc2), on the genuine logs of all three builds | accepted unchanged; malformed axiom lists, `info` diagnostics and output hidden in warning continuations rejected (57 + 14 regression tests) |
| final independent review of v2.0.0-rc2 (Codex, 2026-12-06) | **PASS**: no remaining mandatory correction, no new material defect; 88 protected files byte-identical, 61 genuine logs and 22 targeted probes as expected ([summary](docs/FINAL_REVIEW_SUMMARY.md)). v2.0.0 changes no mathematical or executable artifact of rc2 |
| independent kernel replay (Nanoda 0.4.17) | R-cores, mask bridge, generic coverage soundness, and the full **modular** lower-eight theorem (7,534 declarations): accepted |
| single-file submission: compile (×3), `leanchecker` replay (×2), axiom closure, exact statement | passed (author system and independent AI audit); not replayed by Nanoda |
| deterministic regeneration of all generated files and of the submission file | byte-identical (Windows) |
| PequalNP authoritative checker, on the submitted commit `dd95cb6a` | **ACCEPTED (checker exit 0)**: [official verdict](https://github.com/open-goat/pequalnp-proofs/pull/164821#issuecomment-7410133557), 2026-12-04 11:27 UTC. Task L-pcx-726 listed as checked. Last observed 2026-12-06 23:58 UTC ([record](verification/upstream_status_2026-12-06T2358Z.json)); unchanged since the observation of 05:56 UTC ([record](verification/upstream_status_2026-12-06.json)) |
| pull request #164821 merger | **not merged** (open) at that observation. The project's default branch holds a *different* file at the unit path `lean/PEqualNP/Outside/L_pcx_726.lean` (36,489 bytes, landed 2026-12-05; observed 2026-12-07 01:53 UTC), so the `checked` task status does not by itself identify this submission. That file is not used or evaluated here |
| contribution-credit registration | not confirmed (no credit record observed) |
| same checker, run locally | did not complete (memory); historical, unchanged |
| human peer review | none |
| mathematical novelty | not established; checker acceptance does not bear on it |

## Credits

Builds on the PequalNP definitions and on:
- maximedelboo's `L_meta_9208` (PR #14596);
- Zamua's `L_meta_9237`;
- MrMaleficus's `L_meta_9250`;
- research archive v1.0.0 (Mizuho T., with Codex, Claude and GPT assistance).

The compression study was directed by the human researcher Mizuho T. Its new theory, tools and report were produced by Claude (Anthropic). It was independently audited by Codex (OpenAI), whose audit found the harness defects and the exposition errors corrected in rc1 and carried out the Nanoda verification; Codex's targeted re-audit found the three residual issues corrected in rc2, and its final independent review of rc2 found no remaining mandatory correction. See [ATTRIBUTION.md](ATTRIBUTION.md).
