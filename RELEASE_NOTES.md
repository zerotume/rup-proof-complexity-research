# PHP(5,4): A Lean-Certified Lower Bound of Eight

Prepared Release notes for v1.0.0. Substantive content is human-approved; the local release is frozen. External publication requires separate authorization. No public Release URL or publication date has been assigned.

A Lean-Certified Lower Bound of Eight for Minimum-Length RUP Refutations of PHP(5,4) — Mizuho T., Independent Researcher. Research Note / Preprint, version 1.0.0.

The Lean theorem RUPResearch.CertifiedBounds.php54_ge8 excludes every original-definition PHP(5,4) RUP run containing the empty clause with length at most seven. Length counts every learned clause including the empty clause. The conservative formal interval is 8 ≤ L*(PHP(5,4)) ≤ 24; the exact minimum and length-12 tasks remain unresolved.

The proof instantiates maximedelboo's L_meta_9208 first-clause robustness architecture at depth five, with eleven symmetry classes, 5,378 coverage nodes and nine learned-clause certificates. Zamua supplied the earlier lower bound seven and restriction framework. MrMaleficus supplied the existing twenty-entry witness and exported bound 24; rechecking it was not rediscovery.

This human-directed research received substantive mathematical assistance from GPT, Codex and Claude: discussion/planning; derivation, experiments, implementation and formalization; mechanization and separate AI-assisted validation, respectively. The manuscript and contribution history give finer distinctions, evidence limits and corrections.

The historical audit rebuilt 245 modules, inspected 285 axiom reports, passed 34 sampled leanchecker replays and eight discriminating Lean controls. Mathlib dependencies were prebuilt. No human academic peer review or official PequalNP acceptance is claimed. These earlier observations were not rerun for typesetting.

Attachments: Research_Note.pdf (extended manuscript, Appendices A-C), Research_Note.tex (self-contained source), rup-minimum-lb8-source-release.zip (unchanged reviewed Lean package), README.txt (reproduction/licensing guide), DEPOSIT_SHA256SUMS.txt (four attachment hashes). Run the extracted package's python tools/reproduce.py verify before its documented full build.

The five prior-art questions U1-U5 remain unresolved. No originality or exact-minimum claim is made. The extended manuscript, its LaTeX source and newly authored research prose are licensed under CC BY 4.0 to the extent Mizuho T. holds the necessary rights. Inherited materials, mathematical sources and tools retain Apache-2.0 or their existing licenses and attribution notices. This grant asserts no copyright ownership over otherwise unprotected AI-generated material and imposes no copyright restriction on material not subject to such rights. License: https://creativecommons.org/licenses/by/4.0/. Subsequent corrections will be versioned without replacing this historical artifact.
