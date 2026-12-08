# Final independent review of v2.0.0-rc2: sanitised summary

> **This is a sanitised derivative**, prepared by the author system (Claude) for the v2.0.0 release. It summarises the final targeted independent review report written by Codex (OpenAI) on 2026-12-06. Local filesystem paths, private workspace names and raw command logs are omitted; the review's evidence files stay in a private workspace and are not distributed. Every substantive finding, verdict and limitation of the original is preserved below. Where wording is quoted, it is marked.

## Verdict

> "**PASS. The package is ready for human-authorised release.**"

- No mandatory release correction remained within the agreed audit scope.
- No new concrete material defect was found.
- The review states that it is an independent AI review, **not human academic peer review and not a novelty determination**, and that formal release requires separate human authorisation. The human researcher then authorised the preparation of this formal release (2026-12-06); its publication is a separate human action (see [ATTRIBUTION.md](../ATTRIBUTION.md)).
- **Scope.** The review was a *targeted* review of the three findings of the previous re-audit (N01–N03), the rc1→rc2 changes, integrity and preservation. It reused the earlier full audits after establishing input identity (below). It was not a new comprehensive mathematical audit.

## Required findings

| finding | result | independent evidence (summarised) |
|---|---|---|
| N01 outdated upstream status | **resolved** | The prose and the dated public record distinguish official checker acceptance of the submitted file, checked-list task status, the unmerged pull request, unconfirmed credit registration, no human peer review and no novelty conclusion. The record matches its saved raw responses (including the GitHub App owner from the comment-list response) and the previous independent observation. Historical status records and the local resource failures are unchanged. The review made no fresh network observation and inferred no later merger or credit status. Acceptance concerns the submitted file and posted theorem, not the manuscript or its proposed extensions. |
| N02 malformed axiom lists | **resolved** | The original `[,]` reproduction and further empty, leading, trailing, repeated-comma, wrapped-empty-field and invalid-token cases are rejected. Genuine single-line and wrapped lists and legitimate no-axiom reports pass. The grammar agrees with the relevant Lean 4.36.0 printing code and with real-compiler fixtures. |
| N03 ignored informational diagnostics | **resolved** | Unexpected `info` headers are rejected for negative, library/audit and positive modules. Unexpected unprefixed output following a warning is rejected by full warning-message pinning. Legitimate pinned `#check` output, axiom reports and warnings still pass. |

## Checks executed by the review

| check | result |
|---|---|
| strict manifest | 143 entries, zero problems; 144 public files including the manifest |
| rc1→rc2 membership and diff | exactly 17 modified and 2 added files; none removed; 125 unchanged |
| protected artifacts | all **88** byte-identical, including **58/58 Lean files**, analysis and experiments, generators, assembler, positive-control derivation tool, toolchain pin, submitted proof, statement and closure |
| existing regression tests | **57 passed**; the 14 opt-in fixture tests correctly skipped in that invocation |
| separate real-Lean fixture suite | **14 passed** (14.79 s test time; core Lean only; sequential processes) |
| genuine-log replay | all **61 logs** accepted: first audit build 26 modules / 108 reports / 26 negatives; rc1 build 29 / 116 / 26; earlier selective run 6 / 8 / 26 |
| independent targeted probes | **22 expected outcomes**: malformed lists, forbidden axiom, truncated reports, info headers, injected warning continuations, changed and unexpected warnings rejected; genuine controls and a CRLF variant accepted |
| warning specification | all **52 warnings in 14 modules** independently extracted from both earlier full-build logs and matched exactly to the pins; all 29 source hashes match |
| specification and build delta | removing only the documented warning fields, total and derivation annotation yields the original specification; the build implementation's syntax tree is unchanged apart from its module docstring |
| new test record | the public rc2 test record matches the private execution record, apart from its explanatory note |
| PDF and privacy | the 28-page rc2 PDF rendered and inspected (all contact sheets, enlarged checks of the changed status and policy pages); approved author metadata; no embedded files or observed clipping. A whole-package text and metadata scan found only six synthetic test-path matches |
| preservation | the rc2 workspace (664 files) unchanged; earlier histories intact (below) |

The compiler binary's SHA-256 matched the previously verified Lean 4.36.0 executable. One initial regression invocation failed for an environmental reason (temporary-directory permissions in a sandbox); its failure record was kept, and the approved re-invocation passed. The review classifies this as not a candidate defect.

The review found the substantive manuscript changes confined to release status, verification policy and history, and attribution of remediation and review work. Mathematical exposition, references, licence scopes and earlier attribution were preserved.

## Assessment of strict parsing and warning pinning

- No observed material correctness or reproducibility problem for this pinned release. Every genuine log from three builds passes. The real-Lean tests confirm wrapped output, no-axiom reports, `#check` output and the warning-continuation behaviour. The warning pins were independently re-derived, not taken from the author's specification. No expected axiom names, propositions, negative-control locations or source hashes were weakened.
- **Compatibility limit (disclosed, not a defect).** The parser is deliberately narrower than an arbitrary future Lean diagnostic format. Different linter wording, positions, ordering, wrapping or toolchain behaviour can cause a **false rejection**, which then requires review of the pins or grammar. In the review's words, this is "not permission to relax checks automatically". The three permitted axiom names fit the grammar.
- Successful finite regression testing is not a proof that the tooling has no possible defect.

## Reused evidence and remaining non-blocking limitations

After establishing input identity and historical integrity, the review reused, without repeating: the earlier full and selective builds, the integrated submission compilation and `leanchecker` results, the Nanoda replays, generation and reassembly, the numerical checks and the bibliography review. Only small core-Lean fixtures were compiled.

Remaining residuals, non-blocking under the human scope decision:
- **N04:** saved-log content revalidation does not authenticate hashes stored in a supplied build report (documented).
- **N05:** `--reuse-out` output freshness remains a timestamp heuristic (documented).
- **N06:** the escape-compatibility sentence could distinguish the compatibility of the residual defaults `D` more explicitly from the admissibility premise of the added set `T`; the theorem is unchanged.
- **N07:** the Nanoda recipe leaves the configuration file's name and copy step implicit.
- **Trusted-base wording (optional):** erroneous generated data can also be a *different valid encoding* rather than necessarily being rejected; a sound checked bridge cannot prove a false proposition.

Other limits remain as disclosed: no human peer review and no established novelty; R0, W1 and N4 are written rather than formalised; Linux and clean-machine reproduction untested; measurements from one environment; some bibliography details only partially checked; checker, exporter, binary and dependency provenance trusted; Nanoda checked the modular theorem, not the integrated submission; the exact minimum RUP refutation length is not determined. The review notes that release readiness does not enlarge these claims.

## Integrity anchors confirmed by the review

| artifact | SHA-256 |
|---|---|
| rc2 public manifest | `59085cbe7593ca52bbaf406130d96055823c100d26e3c36b00b03b9255a1e4aa` |
| submitted proof (unchanged) | `5d320dfb018db078c3fb66daad53cbe117fb38a8fa9a0944a31a0ea1a240320d` |
| rc2 PDF | `22e57342adb37805ffbdc2e601e05293bc38180966e2709eba2a56e383c56fa8` |

Preserved historical records verified by the review: rc1 workspace 1,124 files; previous re-audit 349; preparation 850; original compact audit 512; manifests and checkpoints of the re-audit (347), compact audit (510), rc1 candidate (141), original public package (104), frozen v1.0.0 (279), submission audit (465) and research checkpoint (633). All matched.

**Mandatory corrections: none.** The review states that nothing was committed, pushed, tagged, uploaded, published or submitted during it.

## Relation to v2.0.0

v2.0.0 was prepared from the reviewed rc2 candidate. No mathematical or executable verification artifact changed; only release metadata, documentation, attribution, sanitised verification summaries and packaging changed. See [RELEASE_NOTES.md](../RELEASE_NOTES.md) and [VERIFICATION.md](VERIFICATION.md) (Stage 5).
