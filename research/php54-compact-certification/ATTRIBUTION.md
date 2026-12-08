# Attribution and provenance

This file states who contributed what. It is based on:
- the conversation records of the study;
- the attribution files of research archive v1.0.0;
- the audit reports.

It records contributions and makes no claim of academic priority. Where an origin cannot be established, it says so. A namespace, file header or implementation location is not evidence of intellectual authorship.

*Revised for v2.0.0-rc1:*
- the account of the interrupted coverage search is corrected (audit finding F04);
- inherited and local robustness lemmas are separated (F13);
- the independent audit and the remediation are credited.

*Revised for v2.0.0-rc2:* Codex's targeted re-audit, the human decision to prepare rc2, and the rc2 corrections are credited. No earlier row is changed.

*Revised for v2.0.0:* Codex's final independent review, the human authorisation of the formal release preparation, and the release preparation are credited. No earlier row is changed.

## Inherited (prior work this study builds on)

| contribution | contributors |
|---|---|
| PequalNP definitions: `PHP`, clauses, unit propagation, RUP runs | PequalNP repository contributors |
| Robustness definitions (`Closed`, `Calm`, `Cons`, `RobS`), `robS_sound`, the first-clause robustness strategy, UP/RUP formula domination (`up_dom`, `rup_dom`) and strategy-level symmetry transport (for PHP(4,3), `Pm_transport`) | maximedelboo, `L_meta_9208`, [PR #14596](https://github.com/open-goat/pequalnp-proofs/pull/14596) |
| Local v1.0.0 extensions placed under the inherited namespace: robustness-level formula domination (`rob_formula_dom`), `rob_learn`, arbitrary-bijection robustness transport, `no_short_completion`, tautology handling, depth projection | Codex's local generalisation and formalisation in v1.0.0. This is not upstream authorship and not a claim to originate domination or renaming; see the v1.0.0 CONTRIBUTION_HISTORY and ATTRIBUTION_CORRECTION |
| Previous lower bound seven and the placement-restriction framework | Zamua, `L_meta_9237`, [PR #13726](https://github.com/open-goat/pequalnp-proofs/pull/13726) |
| Formal upper bound 24 | MrMaleficus, `L_meta_9250`, [PR #13389](https://github.com/open-goat/pequalnp-proofs/pull/13389) |
| The v1.0.0 PHP(5,4) lower-bound-eight proof: catalog, coverage DAG, certificates | Mizuho T. (human researcher); Codex (derivation, implementation, certificates); Claude (mechanization of the inherited reduction `AuditGlue`, audits); GPT (research discussion, as recorded in v1.0.0). Details are in the v1.0.0 CONTRIBUTION_HISTORY |

## This study (2026-12-02 to 2026-12-04)

| contribution | kind | origin | evidence |
|---|---|---|---|
| Framing the 512 KiB limit as a research question about compact representation, with an explicit list of technique families: bitsets, DAG and hash-consing, shared tables, symmetry reconstruction, partial orders, generalised robustness lemmas, classification of exceptional configurations, space–time trade-offs | research question and direction | human researcher (Mizuho T.) | task brief, 2026-12-02 |
| Lemmas F1, F2, A and Lemma R-cores: formulation, proofs, Lean formalisation; concrete default polarity; cores and escapes; counterexamples N1–N4; deterministic core discovery | AI-originated mathematical derivation and formalisation | Claude | first formulated in Claude's work (2026-12-02, 23:15–23:53 UTC) before any human message named defaults, cores or escapes; `theory/RCores.lean` |
| Preserving R-cores as a separate generic contribution, formalising it independently of PHP, keeping a generic/PHP boundary | research direction | human researcher | brief of 2026-12-02 23:47 UTC and instruction of 2026-12-03 00:03 UTC |
| Directing reuse of the released symmetric DAG and bounding further brute-force search | research direction | human researcher | brief of 2026-12-02 23:47 UTC |
| Interrupted coverage-search call | event, not a contribution | — | see below |
| Mask layer, enumeration, PHP fast checker, coverage verifier and its soundness proofs, hybrid encoding, kernel-cost diagnosis, integration, assembler, documentation | formalisation, implementation, experimental execution, editorial work | Claude | Lean and Python sources; experiment log |
| Research directions recorded but not pursued: polarity-based strategies, red-black-tree-style local repair, ladder/layered representations, partial orders/lattices/dominance, dynamic programming, general verified certificate checking | human-originated directions and analogies, with AI extensions | human researcher (directions and analogies); Claude (concrete layering and DAG observations) | brief of 2026-12-03 02:34 UTC; research backlog |
| Requirements to preserve failed experiments, to label status and origin, to separate research from submission engineering, and for independent cross-agent verification | methodology | human researcher | task briefs |
| Conservative 19 MB single-file consolidation (the starting point) | implementation | Codex | earlier preparation workspace |
| First independent audit, of the submission: reproduction, statement and axiom checks, fidelity, representation-equivalence proofs (`CovSpec`/`CovOK`), controls, corrected counts | independent verification | Codex | audit report, 2026-12-03 |
| Commit and push of the submission under explicit human authorisation; manual opening of the pull request | release action | human researcher, with Codex executing the authorised git commands | audit commit record |
| Second independent audit, of the release package: mathematical and engineering review; reproduction and numerical checks; identification of the build-harness defects (F01, F02, F09); correction of the historical account of the coverage search; the escape-budget off-by-one in the written proof (F03); Nanoda feasibility study and verification of the generic and full modular results; privacy and licensing review | independent verification and auditing | Codex | audit report, 2026-12-04 (summarised in [docs/VERIFICATION.md](docs/VERIFICATION.md)) |
| Decisions for the first release candidate (v2.0.0-rc1): retain the repository, preserve v1.0.0, a separate major research release v2.0.0-rc1, the future location `research/php54-compact-certification/`, the licence scopes | release decisions | human researcher | brief of 2026-12-04 |
| Remediation of the audit findings: corrected harness and tests, corrected exposition, numerical conventions, provenance, licensing text, verification record, regenerated report | implementation, verification, editorial work | Claude | v2.0.0-rc1; private remediation records |
| Targeted re-audit of v2.0.0-rc1: independent identity, preservation and control-build checks; the outdated upstream status (N01), the malformed axiom-list acceptance (N02) and the unchecked informational diagnostics (N03); optional hardening items | independent verification and auditing | Codex | re-audit report, 2026-12-06 |
| Decision to prepare v2.0.0-rc2 for the three re-audit corrections, retaining the approved author line | release decision | human researcher | brief of 2026-12-06 |
| Corrections of N01–N03: strict axiom-list grammar, info-diagnostic rejection and pinned linter warnings, regression tests, independent upstream-status observation, documentation and report updates | implementation, verification, editorial work | Claude | v2.0.0-rc2; private remediation records |
| Final targeted independent review of v2.0.0-rc2: identity, protected-artifact and preservation checks; regression and real-Lean fixture tests; replay of 61 genuine logs; 22 independent probes; independent re-derivation of the 52 warning pins; PDF and privacy review; verdict PASS with documented non-blocking residuals | independent verification and auditing | Codex | final review report, 2026-12-06 (sanitised summary: [docs/FINAL_REVIEW_SUMMARY.md](docs/FINAL_REVIEW_SUMMARY.md)) |
| Authorisation to prepare the formal v2.0.0 release locally from the audited rc2 candidate, retaining the approved author line, licence scopes and attribution; publication reserved for a separate human action | release decision | human researcher | brief of 2026-12-06 |
| Preparation of v2.0.0: version and status updates, the sanitised final-review summary, the dated upstream observation, release documentation, report regeneration, manifest and archive | editorial work, verification, packaging | Claude | this release; private preparation records |

### The coverage-search call (corrected account)

On 2026-12-02 at 23:46 UTC, Claude proposed running `coverage_dfs.py 300000`, an unsymmetrised coverage enumeration estimate.
- **The tool call was interrupted.** Its tool-result record states explicitly that it was stopped while running, without a permission prompt, and that it may have executed in part or in full.
- The reviewed evidence does not establish how much computation completed, and there is no usable search result.
- The human researcher's brief that followed (23:47 UTC) directed reuse of the released symmetric DAG and bounded further searches.
- The interruption notice in the record is tool-generated, and it is not attributed here as a human conceptual contribution.

*Correction history:*
- the research log of the time said "aborted";
- the v1.1.0-rc1 preparation package said "declined at the permission prompt; never executed", which was wrong;
- Codex's audit found the contradicting record (its own initial reading had also overlooked it).

The earlier records are preserved unchanged.

## Uncertain origin

- The task briefs were pasted into the sessions. GPT's role in earlier research discussion is documented in v1.0.0. Whether parts of the wording of later briefs were drafted with another assistant (for example GPT) is **not recorded**. We therefore attribute the briefs to the human researcher as their issuer, not as proof of independent authorship of each sentence.
- Issuing a prompt is not by itself evidence of independent human derivation. Conversely, human direction is not erased because implementation was AI-assisted.
- Conversational exchanges in other sessions, outside these records, are not attributed.

## Verification is not authorship

The Lean kernel, Nanoda and Mathlib check the proofs. AI cross-checking (Claude ↔ Codex) is not human peer review.

## Authorship

AI systems are not listed as authors. The approved public name of the human researcher is Mizuho T. Authorship decisions, licensing and publication rest with the human researcher.
