# RUP proof-complexity research

**Mizuho T. — Independent Researcher**

This is a locally frozen, unpublished version 1.0.0 research archive. It studies the minimum number of clauses learned in reverse unit propagation (RUP) refutations. A learning step can contain many internal unit-propagation deductions; length counts learned clauses, including the empty clause.

## PHP(5,4): certified lower bound eight

The unconditional Lean theorem excludes every legal PHP(5,4) RUP refutation of length at most seven under the original PequalNP definitions. The conservative formal interval is **8 ≤ L*(PHP(5,4)) ≤ 24**. The exact minimum and the length-12 tasks remain unresolved. There is no lower-bound-nine or new length-20 theorem in this archive.

The first-clause robustness architecture is inherited from maximedelboo's [L_meta_9208, PR #14596](https://github.com/open-goat/pequalnp-proofs/pull/14596). Local work applies it at depth five to PHP(5,4), with eleven first-clause classes, a 5,378-node semantic coverage certificate, nine learned-clause certificates, robustness-level preservation and shared-witness engineering. Zamua's [L_meta_9237, PR #13726](https://github.com/open-goat/pequalnp-proofs/pull/13726) supplies the previous lower bound seven and twenty-placement framework. MrMaleficus's [L_meta_9250, PR #13389](https://github.com/open-goat/pequalnp-proofs/pull/13389) supplies the existing twenty-entry witness and exported upper bound 24; this project extracted and Python-rechecked that same witness.

## Research record and reproduction

The [reviewed milestone](research/php54-lower-bound-8/README.md) contains all 245 audited Lean sources, build inputs and reviewed documentation, preserved byte-for-byte. Start with the [research note](research/php54-lower-bound-8/RESEARCH_NOTE.md), [proof guide](research/php54-lower-bound-8/LOWER_BOUND_8.md), [reproduction guide](research/php54-lower-bound-8/REPRODUCIBILITY.md) and [audit summary](research/php54-lower-bound-8/INDEPENDENT_AUDIT_SUMMARY.md).

Run this integrity-only command from this directory:

~~~text
python research/php54-lower-bound-8/tools/reproduce.py verify
~~~

For a full mathematical rebuild, follow the pinned setup and bounded build/check commands in the reproduction guide. The prior separate AI-assisted audit rebuilt 245 modules, inspected 285 axiom reports and passed 34 sampled leanchecker replays. It used prebuilt Mathlib dependencies; sampled replay is not exhaustive or a second independently implemented kernel. No Lean compilation was performed for this publication preparation.

The extended publication manuscript adds Appendices A-C to the reviewed body. The frozen Release attachments are Research_Note.pdf, its self-contained Research_Note.tex, the unchanged proof ZIP, README.txt and DEPOSIT_SHA256SUMS.txt. **The future repository and Release URLs require completion after explicit publication authorization; no Release exists as part of this preparation.** Large binary attachments are managed outside this source tree.

## Human-AI collaboration and review status

This is human-directed, substantially AI-assisted mathematical research. GPT assisted mathematical discussion and planning; Codex performed mathematical derivation, experiments, implementation, Lean formalization and certificate construction; Claude performed mechanization, independent-environment checks and audit work. Lean kernel checking is a verification mechanism, not authorship. Human direction does not imply independent derivation of every component. See [contribution provenance](CONTRIBUTION_HISTORY.md) and [attribution corrections](ATTRIBUTION_CORRECTION.md).

The human has approved the substantive content of the extended manuscript and Appendices A-C for publication. External publication requires separate authorization. This approval does not imply independent human derivation of every proof component. Historical status statements in the preserved milestone retain their original scope. No human academic peer review or official PequalNP acceptance has occurred. Conversation-based conceptual attributions remain human-reported where the records have not been reviewed; no private conversations are distributed.

## Citation, corrections and future milestones

Suggested citation: Mizuho T. *A Lean-Certified Lower Bound of Eight for Minimum-Length RUP Refutations of PHP(5,4)*. Research Note / Preprint, version 1.0.0, unpublished. No publication date, DOI or ORCID has been assigned. [CITATION.cff](CITATION.cff) uses the approved public name.

When public hosting is established, report mathematical errors, reproduction failures, attribution corrections or relevant literature through that repository's issue interface, giving the version, theorem/file and evidence. Until then no public reporting URL is asserted. Unresolved prior-art questions U1-U5 are preserved in the correction record; no academic-novelty claim is made.

Future research includes robustness-guided DP, restriction overlap, transition compatibility, graph/hypergraph reductions and reusable certificates. These are a research agenda, not additional certified bounds. Store future milestones separately rather than overwriting this one.

See [RELEASE_NOTES.md](RELEASE_NOTES.md) for version 1.0.0 release notes and [NOTICE.md](NOTICE.md) for licensing scope. The approved manuscript/new-prose license is CC BY 4.0, subject to the rights and inherited-material scopes in that notice.
