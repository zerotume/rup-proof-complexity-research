# Separate AI-assisted audit summary — lower bound eight

This is a newly written, sanitized summary of Claude's seven-document audit dated 2026-11-29, not a silently edited audit report and not a new independent audit by the packaging assistant. The original reports and machine-specific logs remain preserved outside this public package. Claude issued Verdict A, finding the lower bound verified in a separate AI-assisted rebuild, with documentation remediation needed for the release. That mathematical audit reported no critical or high-severity finding. The later citation audit found a publication-blocking attribution error; this revision corrects the exposition without changing the theorem or the original audit records.

## Scope and reconciled observations

| Observation | Audit result | Meaning |
|---|---:|---|
| Isolated clean source rebuild | 245/245 modules passed | 243 research modules plus two original definitions |
| Sum of per-module elapsed times | 4,612.91 s | Sequential proof build, about 77 min; not a universal benchmark |
| Maximum reported process working set | 2,062 MB | Approximately 2.1 GB; one process at a time, two threads |
| Final assembly alone | 6.35 s | Excludes the preceding 244 modules |
| Printed axiom reports | 285/285 | Exactly `propext`, `Classical.choice`, `Quot.sound` |
| Sampled `leanchecker` replay | 34/34 passed; 557 s | Default mode, separate from compilation |
| Research olean hash agreement | 234/243 | Includes final assembly and all generated certificate modules |
| Frozen snapshot manifest | 740/740 hashes matched | All 243 research Lean files also covered |
| Lean tamper controls | 8/8 behaved as expected | Six rejected; injected axiom and `sorry` exposed in axiom reports |
| Compiler diagnostics | 25 benign warnings | No compiler errors or `sorry` warnings in the clean chain |

The compilation total and peak were recalculated during packaging from all 245 audit result records and match the report. The final-module time was read from its result record. The 34 replay records and all source hashes were also reconciled. Packaging checks are not independent repetitions of the audit's mathematical experiments.

The replay sample included the final assembly, reduction machinery, all eleven certified roots (base, coverage, nine learned clauses), core definitions and the heaviest certificate files. The nine nonidentical handwritten oleans were `StateModel`, `SourceRobustness`, `CatalogCoverage`, `CatalogRenaming`, `CoverageSemantics`, `OrbitCatalog`, `KernelSupport`, `StableReuse`, and `LearnedCertificate`. All were independently compiled successfully. Binary identity is supplementary evidence, not the criterion of theorem correctness.

## Statement, completeness and adversarial checks

The audit elaborated the target statement in a separate module using only the original repository definitions, then applied the research theorem. It also derived the repository's prior lower bound seven. An attempted substitution of the stronger exclusion through length eight was rejected. The original definition files matched the repository checkout; release provenance separately records their Git-blob line-ending differences.

The catalog cross-check found eleven disjoint orbits containing exactly the independently enumerated 4,505 minimal clauses, with no extras or omissions. Two orbits are original clauses; nine are learned-clause cases. The actual Lean theorem needs a covering catalog, and its completeness is proved by the 5,378-node semantic coverage certificate; it does not trust this enumeration.

The Lean controls corrupted a learned literal, removed a representative, corrupted a stable witness, forged a non-RUP coverage leaf, supplied a depth-four root instead of depth five, and strengthened the conclusion. Lean rejected each. Separate injected-axiom and `sorry` controls compiled but were detected by axiom inspection. These deliberately invalid sources are excluded from this package.

The earlier auxiliary Python checker's optimized-execution vulnerability had been corrected. The audit rejected all 28 regression attacks both normally and under `python -O`; the valid historical ten-record bundle still passed. Additional testing rejected 22 of 24 schema/forgery attacks; the two acceptances were benign (an ignored unknown field and the already pinned default claim). Of 300 mutations, 289 were rejected; the remaining eleven were semantically true, with no accepted false claim found. The historical bundle contained 16,260 nodes and 265,835 branch witnesses. None of that bundle or checker is a premise of the final Lean proof.

## Trust boundary and independence

The audit used Lean 4.36.0 and pinned, prebuilt Mathlib dependencies. It did not rebuild Mathlib from source, replay every module with `leanchecker`, perform a `--fresh` replay of the complete import closure, or use an independently implemented second kernel. The 34 replays use Lean's own checking infrastructure. The lower bound nine, the twenty-entry witness inside `L_meta_9250` and later dominance framework were outside its numerical certification scope. The upper bound 24 was read from an existing repository-checked artifact, not recompiled by this audit.

Claude rebuilt the complete proof in a separate AI-assisted audit environment, but also contributed a generic-over-formulas mechanization of the inherited first-clause reduction (instantiated at depth five). Claude’s earlier provenance assessment incorrectly assigned the strategy to Codex; the subsequent citation audit corrected that attribution. The public records for inherited contributions `L_meta_9208` and `L_meta_9198` disclose Claude Code assistance. No evidence establishes shared sessions between those contributors and this project’s assistants. This is not independent human academic peer review. Human-directed review and revision requests are established; a complete final manuscript read-through and publication approval remain pending. Lean checks the resulting proof terms. Neither AI review nor kernel checking establishes academic novelty, social attribution, official repository acceptance or journal publication.

## Remediation in this release

- **V2-M1:** The proof guide and research note now explain the actual Lean architecture, not the older Python representation.
- **V2-M2:** Ordered, pinned reproduction instructions and a bounded, resumable driver replace commands that referenced absent scripts.
- **V2-L1:** Later research is confined to explicitly labeled limitations and future work; later sources are not shipped.
- **V2-L2:** Original machine-specific logs are omitted, while measurements and audit scope are preserved here.
- **V2-L3:** Full build, final module and sampled replay times are stated separately.
- **V2-L4:** Auxiliary checker usability limitations are historical and outside the released proof chain; no unsupported claim that these nits were fixed is made.
- **V2-L5:** `PROVENANCE.json` records the verified local repository commit, pins, definition hashes, source-set identity and audited snapshot manifest hash.

The seven source documents summarized are `AUDIT_REPORT_V2.md`, `THEOREM_DEPENDENCY_AUDIT.md`, `REPRODUCIBILITY_REPORT.md`, `ADVERSARIAL_TEST_RESULTS.md`, `PUBLICATION_READINESS.md`, `CONTRIBUTION_PROVENANCE_REVIEW.md`, and `CHECKPOINT.md`. They are external audit records, not files a reproducer must obtain to compile this release.

## Subsequent citation audit

The first-clause strategy was previously misattributed to Codex in contribution-provenance assessment. It is inherited from maximedelboo’s `L_meta_9208` (PR #14596). Claude’s `AuditGlue` contribution is a local mechanization of that strategy. See the dated [ATTRIBUTION_CORRECTION.md](ATTRIBUTION_CORRECTION.md). The original seven mathematical-audit reports and seven citation-audit reports remain unchanged outside this public package. Corrected wording does not resolve the five open prior-art questions or constitute a new independent review.
