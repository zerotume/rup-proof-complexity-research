# Release notes: v2.0.0

A separate major research release after research archive v1.0.0. **The v1.0.0 content is unchanged and preserved byte-for-byte.**

- The major version marks a research-methodological milestone: compact kernel-verified certification. It does not mark a software API change.
- The intended repository location is `research/php54-compact-certification/`.
- v2.0.0 is the formal release of the content audited as v2.0.0-rc2. It was prepared under the human researcher's authorisation of 2026-12-06. Publication date and location are assigned at publication.

## v2.0.0 (changes since v2.0.0-rc2)

**Final independent review.** Codex's final targeted independent review of v2.0.0-rc2 (2026-12-06) returned **PASS: ready for human-authorised release**. It found no remaining mandatory correction and no new material defect. Its scope was targeted: the three re-audit findings N01–N03, the rc1→rc2 changes, integrity and preservation. It reused the earlier full audits after establishing input identity. It is an AI review, not human peer review and not a novelty determination. A sanitised summary with every substantive finding is in [docs/FINAL_REVIEW_SUMMARY.md](docs/FINAL_REVIEW_SUMMARY.md) (machine-readable: [`verification/final_review_2026-12-06.json`](verification/final_review_2026-12-06.json)).

**Mathematical and executable artifacts: none changed.** All 88 protected files are byte-identical to the audited rc2 candidate:
- all 58 Lean files;
- the analysis and experiment scripts and data;
- the generators, the assembler and the positive-control derivation tool;
- the toolchain pin;
- the submission `L_pcx_726.lean` (SHA-256 `5d320dfb…`) with its statement and closure.

The verified harness (`tools/build.py`, `tools/logcheck.py`, `tools/check_logs.py`, `tools/verify_manifest.py`), its specification `tools/expected_results.json` (including the 52 warning pins) and its regression tests are also unchanged.

**Changed: release metadata and documentation only.**
- *Modified:* README, these notes, CITATION, NOTICE, ATTRIBUTION, `submission/README.md`, docs (VERIFICATION: new Stage 5 and current upstream status; TRUSTED_BASE; REPRODUCTION), the report and its PDF (version, date, metadata, Stage 5, upstream status, provenance, limitations), `SHA256SUMS.txt`.
- *Added:* `docs/FINAL_REVIEW_SUMMARY.md`, `verification/final_review_2026-12-06.json`, `verification/upstream_status_2026-12-06T2358Z.json`.

**Upstream status re-observed** on 2026-12-06 at 23:58 UTC, unchanged: checker acceptance of the submitted commit confirmed, task L-pcx-726 listed as checked, pull request #164821 open and **not merged**, contribution-credit registration **not confirmed**. **Newly recorded:** the project's default branch holds a *different* file at the unit path `lean/PEqualNP/Outside/L_pcx_726.lean` (36,489 bytes, landed on 2026-12-05; observed 2026-12-07 01:53 UTC). It was already there at the rc2 observation but was not recorded then. The `checked` status therefore does not by itself identify this submission. The other file is not used, evaluated or relied on by this release.

**Not repeated for v2.0.0:** Lean builds, the submission compilation, Nanoda replays, certificate regeneration and numerical experiments. Their inputs are byte-identical to the reviewed ones.

## History: v2.0.0-rc2 (changes since v2.0.0-rc1)

Codex's targeted re-audit of v2.0.0-rc1 (2026-12-06) judged it **conditional pass**. It found no mathematical defect and required three release corrections, made here.

**Mathematical and proof artifacts:** none changed. Every Lean file (including the three positive-control modules added in rc1), the analysis scripts and data, the generators, the assembler, the toolchain and dependency pins, and the submission file (SHA-256 `5d320dfb…`) are byte-identical to rc1.

| re-audit finding | correction |
|---|---|
| N01 outdated upstream status | The PequalNP authoritative checker **accepted** the submitted commit (`ACCEPTED (checker exit 0)`, 2026-12-04 11:27 UTC); the pull request is **not merged**; contribution-credit registration is **not confirmed**. Current status added as a dated record (`verification/upstream_status_2026-12-06.json`) to README, the submission notes, docs/VERIFICATION, docs/TRUSTED_BASE and the report. Historical observations are kept and labelled as such. Acceptance is distinguished from merger, credit registration, human peer review and novelty |
| N02 malformed axiom lists accepted | `tools/logcheck.py` parses axiom lists with an explicit grammar (`name(, name)*`, one line or wrapped by Lean after a comma). Empty brackets, empty elements, leading, trailing or repeated separators, stray whitespace, unexpected tokens and malformed wrapped lists are rejected. "does not depend on any axioms" remains accepted |
| N03 unexpected informational diagnostics accepted | any `info`-severity diagnostic is rejected (Lean 4.36.0 prints informational output unprefixed). Linter warnings in library and audit modules are no longer tolerated generically: exactly the 52 recorded warnings are accepted, by position, code and full text, so output cannot hide in a warning's continuation lines. The documented policy "no other diagnostic or output" now holds as stated |

**Modified files:** `tools/logcheck.py`, `tools/expected_results.json` (`expected_warnings`, `warning_policy`), `tools/build.py` (docstring), `tools/tests/test_harness.py` (+12 tests), `tools/tests/test_lean_fixtures.py` (+4 real-compiler tests); README, CITATION, NOTICE, ATTRIBUTION, these notes, `submission/README.md`, docs (VERIFICATION, TRUSTED_BASE, REPRODUCTION), the report; `SHA256SUMS.txt`.
**Added files:** `verification/upstream_status_2026-12-06.json`, `verification/rc2_tests.json`.

**Verification of rc2** (details in [docs/VERIFICATION.md](docs/VERIFICATION.md), Stage 4):

| check | result |
|---|---|
| harness regression tests | 57/57 (no Lean) + 14/14 (real compiler, core Lean) |
| genuine logs of three independent builds, re-validated by the rc2 checker | all accepted: 108 + 26 (audit build), 116 + 26 (rc1 build), 8 + 26 (re-audit control build) |
| the same inputs and 16 adversarial variants, rc1 vs rc2 checker | genuine: both accept all 61 logs. Adversarial: rc1 accepted 14 of 16 (including the re-audit's `[,]` and `info` reproductions); rc2 rejects all 16 |
| manifest, byte identity of mathematical artifacts | unchanged |

No Lean build of the development, submission compilation or Nanoda replay was repeated: their inputs are unchanged.

## History: v2.0.0-rc1

v2.0.0-rc1 superseded the unpublished **v1.1.0-rc1** preparation. That earlier package is preserved unchanged as a historical record. An independent AI audit (Codex, 2026-12-04) judged it **conditional pass, corrections required**:
- no unsound Lean lemma and no false-positive certificate was found;
- the build harness, exposition, numerical reporting, provenance, licensing text and release metadata needed corrections, which this candidate makes.

### Contents

- Lemma R-cores and the default-polarity robustness lemmas: Lean. They are generic in signature and apply to formulas over a finite variable set.
- Verified bitmask, enumeration, UP-trace and coverage-DAG tools: Lean.
- The PHP(5,4) application, with generated certificates and the final theorem.
- The exact single-file artifact submitted to PequalNP (`submission/`), unchanged.
- Deterministic generators, the assembler, and a bounded build with strict, specification-driven log checking and regression tests.
- A technical report (PDF + LaTeX), documentation indexes, an experimental record (111 historical runs) and a verification supplement (`verification/`).

### Changes in v2.0.0-rc1 since v1.1.0-rc1

**Mathematical and proof artifacts:** none. Every Lean source of v1.1.0-rc1, the generated certificates, the analysis data and the submission file (SHA-256 `5d320dfb…`) are byte-identical. Three Lean test modules were *added* (below).

| audit finding | correction |
|---|---|
| F01 negative controls could pass for the wrong reason | new `tools/logcheck.py` + `tools/expected_results.json`. Each negative control must produce exactly one error at the recorded line and column, inside the named declaration, of category "`decide` proved the proposition false", with the recorded proposition. Exit code exactly 1, no other diagnostics. Real-compiler and synthetic adversarial tests. *(rc1 still ignored `info`-severity diagnostics; corrected in rc2, N03)* |
| F02 incomplete axiom logs could pass | the exact ordered list of 108 fully qualified expected reports (33 in `AuditLibrary`), plus 8 for the new positive-control modules. Missing, duplicate, unexpected, out-of-order, malformed or truncated reports are rejected, as is any axiom outside the three-axiom whitelist. Reports with no axioms are permitted and counted. *(rc1 still accepted empty list elements such as `[,]`; corrected in rc2, N02)* |
| F03 off-by-one in the written R-cores proof | budget accounting `|D| + (k − 1) ≤ K − |B|`, with residual defaults charged; Figure 2 redrawn. The Lean proof was unaffected and unchanged |
| F04 wrong historical account of the coverage search | "declined, never executed" replaced by the evidence-based account: the call was interrupted, and the execution extent is unknown |
| F05 overbroad genericity | finite default cover ⇒ finite variable set; finite exhaustive indexing and fixed-width encodings for coverage; F1/F2/W1 broader; soundness vs completeness distinguished; certificate-equivalence caveat |
| F06 dependency licences | dependencies retain their own licences (the pinned `Cli` is MIT) |
| F07 bibliography | BB25 now "Böving et al." with the full author list checked |
| F08 size conventions | one table with physical / LF-normalised / digit counts and component scopes; ratios recomputed with matching conventions (`analysis/size_conventions.py`) |
| F09 empty or unknown module selection reported success | rejected before Lean runs; selected and executed modules recorded |
| F10 trusted-base overstatement | seven layers separated: logical soundness vs representation, statement selection, assembly, log interpretation, coverage of verification, reporting |
| F11 superseded proposals | v2.0.0-rc1 and the human-approved licence scopes throughout |
| F12 positive-control counts | 8 isolated positive controls = 1 + 1 + 6; `covOKBad` is a supporting theorem, not a seventh coverage positive |
| F13 attribution granularity | inherited `up_dom`/`rup_dom` and strategy symmetry separated from local `rob_learn`, `rob_formula_dom`, arbitrary-bijection transport |
| F14 report layout and metadata | report regenerated; generalisation table widened; metadata updated |
| F15 manifest and build hardening | the manifest rejects duplicates, unsafe paths, CR line endings and malformed lines; generated directories reported separately (`--strict`); fresh output directories required; Lean version checked for `--lean` too; expected `.olean` outputs verified |

**Added files:**
- `tools/logcheck.py`, `tools/expected_results.json`, `tools/check_logs.py`, `tools/derive_positive_controls.py`;
- `tools/tests/test_harness.py`, `tools/tests/test_lean_fixtures.py`;
- `lean/tests/ControlsBasePositive.lean`, `ControlsCatPositive.lean`, `ControlsCovPositive.lean`;
- `analysis/size_conventions.py` and `.json`;
- `docs/VERIFICATION.md`, `verification/`.

**Modified files:**
- `tools/build.py`, `tools/verify_manifest.py`;
- the documentation and report;
- NOTICE, ATTRIBUTION, CITATION, README;
- these notes and `SHA256SUMS.txt`.

### Verification of v2.0.0-rc1

See [docs/VERIFICATION.md](docs/VERIFICATION.md) for the stages: author system, independent audit (including Nanoda), and remediation. Summary of the rc1 remediation runs (2026-12-04/05 UTC; test counts as of rc1):

| check | result |
|---|---|
| harness regression tests | 45/45 (no Lean) + 10/10 (real compiler, core Lean) |
| fresh bounded build of this candidate, 29 modules | 29/29 as expected: 108 + 8 axiom reports, all standard; 26 negatives verified by location, category and proposition; 464.4 s total, peak 2,256 MiB |
| end-to-end adversarial runs | an unrelated error inside a negative control, and a truncated axiom log, both rejected |
| Nanoda reproduction recipe (R-cores scope) | export byte-identical to the audited one; accepted |
| byte identity of the mathematical sources and the submission | unchanged |

The Lean compilation of the submission file and the full Nanoda replay were not repeated, because their inputs are byte-identical to the audited ones.

## Known limitations

- **Upstream:** the authoritative PequalNP checker accepted the submitted file (2026-12-04), but PR #164821 is not merged and contribution-credit registration has not been confirmed (last observed 2026-12-06 23:58 UTC). A different file occupies the unit path on the project's default branch (landed 2026-12-05), so the `checked` task status does not by itself identify this submission. The same checker did not complete locally (memory). Acceptance concerns the submitted file only, not this release's prose, generic results or proposed generalisations. *(Historical: as of 2026-12-04 03:28 UTC the PR was open with no check results.)*
- **Log checker scope:** `tools/check_logs.py` re-validates log content against the specification; it does not authenticate the hashes recorded in a supplied `build_report.json`. With `--reuse-out`, "produced by this run" is a timestamp check. Both are recorded optional hardening items from the re-audit (N04, N05).
- **Log checker strictness:** the axiom-list grammar and the 52 warning pins are tied to Lean 4.36.0 and the pinned Mathlib. A different toolchain, or different linter wording, positions, ordering or wrapping, can cause a **false rejection**; that calls for reviewing the pins or the grammar, not for relaxing the checks automatically (final review).
- **Other recorded, non-blocking items:** the escape-compatibility sentence could separate the compatibility of the residual defaults more explicitly from the admissibility premise of the added set (N06; the theorem is unchanged); the Nanoda recipe leaves the configuration file's name and copy step implicit (N07); the trusted-base text could add that erroneous generated data may also be a different valid encoding rather than being rejected (optional wording). None of these was changed for v2.0.0.
- **No human peer review.** Verification is by the Lean kernel, Nanoda, the author AI system and an independent AI audit.
- **Written results:** R0, W1 and N4 remain written arguments and are not formalised.
- **Portability:** Linux and clean-machine reproduction have not been tested. Python generators on Linux write LF line endings, so raw byte identity with the CRLF-generated files is not expected. No Lake build file is provided.
- **Measurements** come from one 16 GB Windows machine and one Lean version.
- **Bibliography:** some fields were verified only partially.
- **Novelty** has not been established; no priority is claimed.
- **Checker binaries:** the Nanoda binary was not rebuilt from source; the provenance of checker binaries is a trust assumption.
- **The exact minimum** RUP refutation length of PHP(5,4) remains unknown (lower bound 8, formal upper bound 24).
