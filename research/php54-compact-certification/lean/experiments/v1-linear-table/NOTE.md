# Step 3, verifier v1 (superseded) — preserved negative result

Sound and compiling (CovGeneric v1 6.2 s, CovPHP v1 5.6 s), Python mirror accepts the
whole certificate (74,458 data digits). Kernel check NOT feasible within the 2,304 MiB
working-set cap at chunk sizes 250-600 records:

| probe | records | result |
|---|---:|---|
| baseline (no chunk) | 0 | 6.4 s, 1,838 MiB |
| chunk 0 alone, LIMIT 100 / 300 / 450 | 100 / 300 / 449 | 1,827 / 1,857 / 2,026 MiB |
| chunk 0, LIMIT 600 | 599 | cap hit at 9.9 s |
| isolated chunk 1 / 2 / 3 (LIMIT 250) | 249 / 246 / 246 | 2,055 MiB / cap / cap |
| BenchPerm: 1,000 x (sym lookup + tgtOf + 3 pmA) | - | cap at 8.9 s |
| BenchLookup: 1,000 nth? at index 500-900 of covTbl | - | cap at 8.1 s |

Diagnosis: kernel whnf caching retains ~0.7 KB per reduction step within a
declaration (consistent with step 1's 0.18 MiB per leaf). v1 spends up to ~1,000 steps
per shared-node lookup (linear list) and 20 full steps per mask permutation plus a
List.range/map target construction per edge.
Fix (v2): two-level table lookup, early-exit bit permutation on primitive ops, and
permutation codes storing 4*fp(p) directly.
