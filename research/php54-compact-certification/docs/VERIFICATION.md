# Verification record

This document separates **five verification stages**: the author system's own checks, an independent AI audit, the remediation checks of v2.0.0-rc1, a targeted AI re-audit followed by the final corrections of v2.0.0-rc2, and a final independent AI review of rc2, from which v2.0.0 was prepared. The [current upstream status](#current-upstream-status) is recorded separately. Machine-readable evidence is in [`verification/`](../verification/).

None of these stages is human peer review. All were carried out by AI systems (Claude and Codex) at the researcher's request. No stage establishes acceptance by the PequalNP project or mathematical novelty. The project's own checker did accept the submitted file; that is an upstream observation, described below, and not part of these stages.

## Stage 1: original verification by the author system (Claude, 2026-12-02 to 2026-12-04)

- Modular development:
  - every library module compiled;
  - axiom reports showed only `propext`, `Classical.choice`, `Quot.sound`;
  - 4 + 3 + 19 negative controls failed as intended.
- Deterministic regeneration of the five generated files and of the submission, byte-for-byte.
- Submission file: two compilations (137.7 s and 156.6 s) and a `leanchecker` replay (215.4 s).
- Closure walk: 7,297 constants, three axioms. Fidelity of 115 inherited types and 29 bodies.
- Rebuild of the package layout (v1.1.0-rc1 preparation, 2026-12-04): 23 library and audit modules passed.

**Defect in this stage.** The build harness used for that rebuild had defects, later found by the audit:
- an unrelated error inside a negative control was accepted as the intended rejection (F01);
- an incomplete axiom log was accepted (F02);
- an unknown module selection returned success (F09).

The individual results reported in Stage 1 were later re-validated independently (Stage 2). The harness was corrected in Stage 3.

## Stage 2: independent audit (Codex, 2026-12-04 UTC)

An independent review by a second AI system, using its own scripts and a fresh build. Verdict: **conditional pass, corrections required**. No unsound Lean lemma and no false-positive certificate were found. The corrections concerned the harness, the exposition, the numerical conventions, provenance and licensing; they were made in Stage 3.

| check | result | record |
|---|---|---|
| fresh bounded build of the package layout | 23 library and audit modules passed; controls exited with their errors; 289.65 s total, peak 2,253.8 MiB | — |
| axiom reports, checked by name and order | **108/108** expected reports (33 from `AuditLibrary`), only the three axioms | [`audit_log_validation.json`](../verification/audit_log_validation.json) |
| negative controls, checked by reason | **26/26** rejections are the intended `decide … is false` result | same |
| positive controls in clean modules | **8** isolated positive controls pass (1 base + 1 catalog + 6 coverage) | same |
| regeneration | all five generated artifacts byte-identical; submission assembled byte-identically with normal and `python -O` Python | [`audit_regeneration.json`](../verification/audit_regeneration.json) |
| independent finite checks | literal-set UP implementation (not the package's bitmask model) for the base and all nine catalog formulas: 21,700 sets, 85 direct, the stated conflicts, every core escape (510 leaves); D6 counterexample reproduced | [`audit_numerical.json`](../verification/audit_numerical.json), [`audit_catalog_numerical.json`](../verification/audit_catalog_numerical.json) |
| written results R0, W1 | arguments valid under stated qualifications; 24,576 R0 and 448 W1 finite comparisons; tautology control | `audit_numerical.json` |
| structural comparison | 435 of 441 rows equal; five common names differ in expression rows; one candidate-only row | [`audit_structural_comparison.json`](../verification/audit_structural_comparison.json) |
| independent kernel replay | Nanoda accepted all four scopes (below) | [`verification/nanoda/`](../verification/nanoda/) |
| upstream status at 2026-12-04 03:28 UTC (*historical*; superseded by the [current status](#current-upstream-status)) | PR #164821 open, not merged, 0 check runs, 0 statuses | [`audit_upstream_status.json`](../verification/audit_upstream_status.json) |

### Independent kernel replay with Nanoda

Nanoda is a separately implemented type checker for Lean 4. It is distributed with the toolchain as `nanoda_bin`, whose embedded version is 0.4.17. Declarations were exported with `leanexport`, which is bundled with Lean 4.36.0 (commit `611c117b…`) and uses export format 3.1.0.

Configuration for every scope:
- one thread;
- permitted axioms only `propext`, `Classical.choice`, `Quot.sound`, with `unpermitted_axiom_hard_error: true`;
- `Nat` and `String` kernel extensions enabled;
- targets pretty-printed and inspected.

| scope (targets) | exported declarations | export bytes | export SHA-256 | Nanoda time | result |
|---|---:|---:|---|---:|---|
| R-cores and forcing/default lemmas (`rob_forced`, `forced_of_direct`, `rob_defaults_direct`, `rob_cores`, `rob_cores_root`) | 4,585 | 17,924,608 | `856146ba…` | 1.114 s | accepted |
| mask/core bridge (`main_of_covered`, `esc_of_covered`, `escAll_sound`) | 3,234 | 11,873,290 | `8f1e9026…` | 0.609 s | accepted |
| generic UP/coverage soundness (`stepU_sound`, `runTr_sound`, `chk_sound`, `seg_sound`, `cov_catalog`) | 4,612 | 18,086,400 | `2b3bf512…` | 1.014 s | accepted |
| base robustness and the full modular lower-eight theorem (`php54_rob5_base_compact`, `php54_ge8_compact`) | 7,534 | 32,674,174 | `4b8732bd…` | 127.418 s | accepted |

For the full modular theorem:
- Nanoda's peak memory was 433,467,392 bytes (≈ 413 MiB), under a 300 s / 3,500 MiB cap;
- the exporter took 4.332 s with a peak of 1,805,524,992 bytes;
- every exported closure contains exactly the three permitted axioms.

The pretty-printed final statement, in [`php-output.txt`](../verification/nanoda/php-output.txt), is

```
Not (Exists (fun ρ => And (IsRUPRun (PHP 5 4) ρ) (And (Membership.mem ρ ∅) (LE.le (List.length ρ) 7))))
```

over `List (Clause (Fin 5 × Fin 4))`.

**Controls** ([`controls.json`](../verification/nanoda/controls.json), pilot source [`pilot.lean`](../verification/nanoda/pilot.lean)):
- **pilot:** three simple theorems were accepted, and still accepted with the valid theorem moved to the end;
- **wrong proof:** a well-formed export with a theorem type changed from `True` to `False`, keeping `True.intro`, was rejected at definitional-equality checking (exit 101);
- **unapproved axiom, corrected control:** rejected with `export file declares unpermitted axiom "auditPilot"`;
- **unapproved axiom, first attempt:** the export was malformed (missing `isUnsafe` field) and failed at parsing. It is retained, and it is **not** counted as axiom-policy evidence.

**Scope and remaining trust.**
- Nanoda checked the complete **modular** lower-bound theorem and its exported dependency closure. It did **not** replay the integrated single-file submission module. That file is supported by Lean compilation, two `leanchecker` replays and its audited byte identity (SHA-256 `5d320dfb…`).
- Remaining assumptions:
  - the exporter is correct;
  - the exported statement corresponds to the intended one (inspected by pretty-printing);
  - Nanoda's own implementation is correct;
  - the provenance of the executables (the distributed Nanoda binary was not rebuilt from source; hashes in [`TOOLS.json`](../verification/nanoda/TOOLS.json));
  - the hardware and operating system.
- Nanoda is additional evidence. It does not establish infallibility, upstream acceptance, human review or mathematical originality.
- Closure counts from different exporters or walkers (7,534; 7,297; 7,282) count different things and are not directly comparable.

## Stage 3: remediation verification for v2.0.0-rc1 (Claude, 2026-12-04/05 UTC)

New executions for v2.0.0-rc1. They complement Stages 1–2 and do not replace them. (Test counts are those of rc1; Stage 4 adds tests.)

| check | result | record |
|---|---|---|
| harness regression tests (no Lean): negative-control diagnostics, axiom-report completeness, selection, manifest, output isolation, version check | 45/45 passed | [`remediation_tests.json`](../verification/remediation_tests.json) |
| real-compiler fixture tests (core Lean only): unknown identifier, missing import, syntax error, missing/duplicate/extra diagnostics, intended `decide` rejection, positive controls, `sorry`, missing report | 10/10 passed | same |
| discrimination: the original vs the corrected checker on the same inputs | the original accepted the unknown-identifier, wrong-proposition, truncated, malformed, reordered and duplicate cases; the corrected checker rejects all of them | same |
| fresh bounded build of the rc1 candidate (same Lean sources as this release), 29 modules, corrected harness | **29/29 as expected**: 108 library/audit + 8 positive-control axiom reports, 26 negatives verified by location, category and proposition; 464.4 s, peak 2,256 MiB | [`remediation_build_report.json`](../verification/remediation_build_report.json) |
| end-to-end adversarial runs on a scratch copy | an unknown identifier inside `neg2` and an `AuditLibrary` log with 1 of 33 reports are both rejected | `remediation_tests.json` |
| Nanoda reproduction recipe, R-cores scope only | re-export from the fresh build byte-identical to the audited export; Nanoda output identical (4,585 declarations, no errors) | [`remediation_rcores_reexport.json`](../verification/nanoda/remediation_rcores_reexport.json) |
| byte identity of the mathematical sources | every Lean source of the original package unchanged; submission unchanged (`5d320dfb…`) | [CHANGE_INVENTORY](#change-inventory) in the release notes |

**Reused evidence.** The mathematical sources, generated certificates, submission file, toolchain and dependency versions are byte-identical to those audited. The Stage 1 and Stage 2 Lean and Nanoda results therefore remain applicable. The full Nanoda replay and the submission compilation were **not** repeated for this candidate.

**Deferred.**
- the authoritative upstream `checklemma` run, which exceeded 5 GB locally;
- a clean-machine and Linux reproduction;
- a rebuild of Nanoda from source;
- Nanoda replay of the integrated submission file;
- formalisation of R0, W1 and N4.

## Stage 4: targeted re-audit (Codex, 2026-12-06) and final corrections for v2.0.0-rc2 (Claude, 2026-12-06 UTC)

**Re-audit.** Codex re-audited v2.0.0-rc1 independently. Verdict: **conditional pass**, with no mathematical defect and three bounded release corrections. Its own executions:
- byte identity of the original Lean files, analysis data, generators, assembler and submission, and preservation of every earlier workspace;
- a fresh selective real build of the six control modules: all as expected, with 26 negatives and 8 positives;
- independent validation of the rc1 build logs (116 reports, 26 negatives) and of the source/expectation binding;
- adversarial probes, which reproduced the two parser gaps corrected below;
- review of the corrected exposition, the bibliography (including the new SS08 entry) and all 27 pages of the rc1 report.

**Corrections (rc2).** No mathematical artifact changed.

| finding | correction | evidence |
|---|---|---|
| N01 outdated upstream status | current, dated status added (below); historical observations kept and labelled | [`upstream_status_2026-12-06.json`](../verification/upstream_status_2026-12-06.json) |
| N02 empty axiom-list elements accepted (`[,]`) | explicit grammar `name(, name)*`, single-line or wrapped after a comma; anything else is malformed; `does not depend on any axioms` stays valid; Lean never prints `[]` | [`rc2_tests.json`](../verification/rc2_tests.json) |
| N03 `info` diagnostics ignored | `info`-severity diagnostics rejected everywhere; library/audit warnings pinned exactly (52, by position, code and full text), so output cannot hide in a warning's continuation lines | same |

| check (rc2) | result |
|---|---|
| regression tests, no Lean | 57/57 (45 earlier + 12 new: malformed single-line, delimiter and multi-line lists, legitimate lists, grammar unit test, info headers in every module kind, unprefixed output, pinned/unexpected/missing/changed/reordered warnings, legitimate `#check` output) |
| real-compiler fixture tests, core Lean 4.36.0 | 14/14 (10 earlier + 4 new: a genuinely wrapped axiom list accepted; pinned `#check` output accepted; `#eval` output in a negative-control file rejected; `#eval` output that Lean prints as a continuation of a tolerated warning rejected) |
| genuine logs of three independent builds, re-validated with `tools/check_logs.py` | audit build: 108 reports + 26 negatives; rc1 build: 116 + 26; re-audit control build: 8 + 26. All accepted, 0 problems |
| rc1 vs rc2 checker, same inputs | both accept all 61 genuine logs. Of 16 adversarial variants (including the re-audit's `[,]` and `info` reproductions), rc1 accepted 14 and rc2 rejects all 16 |
| warning pins | identical in the audit build and the rc1 build |

**Reused, not repeated:** the full and selective Lean builds, the submission compilation and `leanchecker` replays, the Nanoda replays, regeneration and numerical checks. Their inputs are byte-identical.

**Testing scope.** These tests show that the documented cases are handled as specified. They do not establish the absence of every possible defect in the tooling.

## Stage 5: final independent review (Codex, 2026-12-06) and the v2.0.0 release

**Review.** Codex carried out a final targeted independent review of v2.0.0-rc2. Verdict: **PASS, ready for human-authorised release**, with no remaining mandatory correction and no new material defect. Scope: the three re-audit findings, the rc1→rc2 changes, integrity and preservation; the earlier full audits were reused after input identity was established. It is an AI review, not human peer review and not a novelty determination. Sanitised summary: [FINAL_REVIEW_SUMMARY.md](FINAL_REVIEW_SUMMARY.md); machine-readable: [`final_review_2026-12-06.json`](../verification/final_review_2026-12-06.json).

| check (final review) | result |
|---|---|
| N01, N02, N03 | all resolved |
| strict manifest; rc1→rc2 membership | 143 entries, 0 problems; exactly 17 modified and 2 added files |
| protected artifacts | 88 byte-identical, including 58/58 Lean files and the submission |
| regression tests; real-Lean fixtures | 57 passed; 14 passed (core Lean only) |
| genuine-log replay | 61 logs accepted (108 + 26, 116 + 26, 8 + 26) |
| independent targeted probes | 22 expected outcomes (malformed lists, forbidden axiom, truncated reports, info headers, injected warning continuations, changed warnings rejected; genuine controls and a CRLF variant accepted) |
| warning pins | 52 warnings in 14 modules independently re-derived from both full-build logs and matched; 29 source hashes match |
| PDF, privacy, preservation | 28 pages inspected; only synthetic test-path matches; earlier workspaces and records unchanged |

Non-blocking residuals recorded by the review: N04 and N05 (documented), N06 (escape-compatibility wording), N07 (Nanoda configuration step), an optional trusted-base wording refinement, and the compatibility limit of the strict parser (a different toolchain can cause false rejections). None was changed.

**v2.0.0.** Prepared from the reviewed rc2 candidate under the human researcher's authorisation. Only release metadata, documentation, attribution, sanitised verification summaries and packaging changed. The preparation re-checked the input anchors (rc2 manifest `59085cbe…`, submission `5d320dfb…`, rc2 PDF `22e57342…`), the byte identity of all 88 protected files and of the verified harness, specification and tests, and the regenerated manifest. No Lean build, submission compilation or Nanoda replay was repeated.

## Current upstream status

Last observed by the author system on **2026-12-06 at 23:58 UTC** through read-only GitHub API calls and the project's public task-status endpoint. The record is [`upstream_status_2026-12-06T2358Z.json`](../verification/upstream_status_2026-12-06T2358Z.json). The status is unchanged since the author system's observation at 05:56 UTC ([`upstream_status_2026-12-06.json`](../verification/upstream_status_2026-12-06.json)), which agreed with Codex's independent observation at 05:07 UTC the same day.

| question | answer |
|---|---|
| Did the authoritative PequalNP checker accept the submission? | **Yes.** `ACCEPTED (checker exit 0)` for commit `dd95cb6ad0`, posted on 2026-12-04 at 11:27:57 UTC by the project's GitHub App (`pequalnp-lander-20`, owned by `open-goat`): [verdict](https://github.com/open-goat/pequalnp-proofs/pull/164821#issuecomment-7410133557). Its [workflow run](https://github.com/open-goat/pequalnp-proofs/actions/runs/47214188423) completed with success; the run's metadata SHA is the base-repository context, and the comment binds the verdict to the submitted commit |
| Is the task recorded as checked? | Yes: L-pcx-726 is in the endpoint's `checked` list, not among open gaps. The status does not by itself identify which file it records (next row) |
| Is the pull request merged? | **No**: open, `merged: false`. The default branch holds a *different* file at the unit path `lean/PEqualNP/Outside/L_pcx_726.lean` (36,489 bytes, SHA-256 `afc00bb1…`, landed on 2026-12-05 in a bulk landing commit; observed 2026-12-07 01:53 UTC). This submission (240,440 bytes, `5d320dfb…`) is not that file. The other file is not used, evaluated or relied on here |
| Is contribution credit registered? | **Not confirmed**: no contributor, award or credit record was observed |
| Commit checks? | 0 check runs and 0 statuses on the head commit; this does not negate the posted verdict |
| Is this human peer review? | No. It is a mechanical verdict on the submitted file and its posted statement |
| Does it establish novelty, or cover this release's prose, generic results, proposed generalisations or any library proposal? | No |

The local run of the same checker did not complete (memory); that historical result is unchanged.

<a id="change-inventory"></a>The list of changed and added files is in [`RELEASE_NOTES.md`](../RELEASE_NOTES.md).
