# A Lean-Certified Lower Bound of Eight for Minimum-Length RUP Refutations of PHP(5,4)

**Mizuho T.**  
Independent Researcher

Review release, 2026-11-29. This package contains a Lean proof that every legal RUP refutation of the repository's PHP(5,4) learns at least eight clauses, counting the empty clause. It is not a PequalNP-accepted submission. The exact minimum is unknown. Combining this result with the separately repository-checked upper bound 24 gives **8 ≤ L* ≤ 24**.

Read [RESEARCH_NOTE.md](RESEARCH_NOTE.md) for the full exposition and explicitly separated future agenda; [LOWER_BOUND_8.md](LOWER_BOUND_8.md) is a compact proof guide. The final theorems are `RUPResearch.CertifiedBounds.php54_ge8` and `RUPResearch.CertifiedBounds.php54_length_ge8` in [CertifiedEight.lean](research/rup-minimum/CertifiedEight.lean).

## Reproduce

Follow [REPRODUCIBILITY.md](REPRODUCIBILITY.md) from a fresh extraction. With Python 3.10+ installed, this inexpensive command checks the release without installing anything or starting Lean:

```text
python tools/reproduce.py verify
```

Claude’s separate AI-assisted audit rebuilt all 245 modules in 4,612.91 seconds, with a maximum reported working set of 2,062 MB per Lean process. These observations are not performance guarantees. Final-module compilation alone was 6.35 seconds; it is not the cost of the full proof. Full compilation uses one compiler at a time and two threads. The default driver budget is ten minutes per invocation, with safe resume; the reproduction guide also gives a full-build command.

## Contents and trust

- `research/rup-minimum/`: 243 unchanged audited research Lean modules.
- `lean/PEqualNP/Defs/`: two unchanged original definition modules.
- `lean/`: unchanged toolchain, Lake configuration and dependency manifest.
- `compile-order.json`: all 243 research modules in dependency order; the driver first builds the two definitions.
- `tools/reproduce.py`: new portable build and integrity driver.
- `SOURCE_HASHES.json`, `PROVENANCE.json`, `MANIFEST.json`: source identity, pins and release checksums.
- [INDEPENDENT_AUDIT_SUMMARY.md](INDEPENDENT_AUDIT_SUMMARY.md): sanitized audit scope and observations.
- [CONTRIBUTION_HISTORY.md](CONTRIBUTION_HISTORY.md), [NOTICE.md](NOTICE.md), [LICENSE](LICENSE): provenance and attribution.

All 245 mathematical sources are byte-identical to the audited `lower-bound-8-v2` snapshot. No Python result is a premise of the theorem. All 285 printed audit axiom reports contain exactly `propext`, `Classical.choice`, and `Quot.sound`. The audit used prebuilt pinned Mathlib dependencies; it did not rebuild Mathlib or use a second independently implemented kernel. Its 34 successful `leanchecker` replays were a sample, not a fresh replay of the whole import closure. Claude rebuilt the complete proof in a separate AI-assisted audit environment, but also contributed a generic-over-formulas mechanization of the inherited first-clause reduction (instantiated at depth five). Claude’s earlier provenance assessment incorrectly assigned the strategy to Codex; the subsequent citation audit corrected that attribution. The public records for inherited contributions `L_meta_9208` and `L_meta_9198` disclose Claude Code assistance. No evidence establishes shared sessions between those contributors and this project’s assistants. This is not independent human academic peer review. Human-directed review and revision requests are established; a complete final manuscript read-through and publication approval remain pending.

The manifest hashes every shipped file except itself. It detects changes relative to the supplied manifest, not malicious replacement of both files and manifest; compare the ZIP and manifest hashes with a separately trusted release announcement when one exists. This review release has no published URL or signed release identity yet.

Some unchanged source comments refer to the earlier conditional stage, Python evidence, or old report sections. They are retained for source integrity, not current status: the final `CertifiedEight` assembly discharges every hypothesis in Lean. The authoritative explanation of this release is the new documentation at the package root. Later lower-bound-nine code and historical experiment scripts are deliberately absent; discussion of them in the research note is labeled external, unaudited follow-up work.

## Inherited mathematics and correction

The first-clause robustness strategy is inherited from `L_meta_9208`, contributed by [maximedelboo in PR #14596](https://github.com/open-goat/pequalnp-proofs/pull/14596). That PHP(4,3) proof already combines depth-two robustness after every first learned clause, complete inclusion-minimal coverage, subclause domination, symmetry transport and truncation at the first empty clause. The present work applies and adapts that strategy to PHP(5,4) at depth five; it does not originate the strategy.

The prior lower bound seven and twenty placement restrictions are Zamua’s [PR #13726](https://github.com/open-goat/pequalnp-proofs/pull/13726); the separately exported upper bound 24 is MrMaleficus’s [PR #13389](https://github.com/open-goat/pequalnp-proofs/pull/13389). See [ATTRIBUTION_CORRECTION.md](ATTRIBUTION_CORRECTION.md) for the transparent correction and unresolved prior-art questions. This citation-revised package supersedes the earlier documentation, while retaining every audited Lean byte.
