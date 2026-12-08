# Historical experiments (not part of the default build)

These files document the path to the final design, including failures. They are kept as research records; `tools/build.py` does not build them. Some import modules or generated files that no longer exist in this form (`CompactLib`, `CompactLib2`) or were overwritten by later probes. They are snapshots, and not all of them compile against the final library.

| files | what they tested | outcome (see docs/EXPERIMENTS.md) |
|---|---|---|
| `CompactLib.lean`, `Probe0`, `ProbeK1..K3` | v1 generic library: default-literal lemma, list-indexed witness checker | depth ≥ 2 exceeded 2,304 MiB; ≈ 30 ms and 5 MiB per leaf |
| `CompactLib2.lean`, `P2E1..3`, `P2X1..3` | v2 pair-mask checker with shared enumeration | depth 3 exceeded 2,900 MiB; full enumeration extrapolated to ≈ 740 s and tens of GiB |
| `BenchNone`, `BenchPrim`, `BenchNotation` | 20,000-step kernel loops | primitive `Nat` ops ≈ 2× faster, ≈ 5× lighter than notation |
| `FastK1..3`, `CatProbeK3` | depth probes of the final PHP fast checker | passed; per-leaf ≈ 2 ms (base), ≈ 5 ms (nine formulas) |
| `BenchLookup`, `BenchPerm` | 1,000 table lookups / symmetry applications in one declaration | exceeded 2,304 MiB; isolated the cause of the v1 verifier failure |
| `CovProbe.lean` | last coverage probe (v2, chunk 2 alone) | passed (v1 failed on the same chunk) |
| `AuditRCores.lean` | axiom audit of the first R-cores file and prototype checkers | all three standard axioms only |
| `v1-linear-table/` | first coverage verifier (`CovGeneric`, `CovPHP`, generator): linear shared-state table, linear permutation | **sound but infeasible**: 250-record chunks exceeded 2,304 MiB. Superseded by blocked lookup and early-exit permutation (v2). See its `NOTE.md` |
