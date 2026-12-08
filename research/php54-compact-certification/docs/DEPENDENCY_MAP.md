# Module dependency map

Module names are flat, as in the v1.0.0 release; directories group them by role. Arrows mean "imports". Upstream means `Mathlib.Tactic` and `PEqualNP.Defs.SearchRUP`, which brings in `PEqualNP.Defs.ProofComplexity`.

```
upstream ─┬─> inherited/SourceRobustness ─┬─> inherited/CatalogCoverage ─┐
          │                               └─> inherited/AuditReduction   │
          ├─> inherited/StateModel ───────────> inherited/CatalogRenaming <┘
          │                                       └─> inherited/CoverageSemantics ─> inherited/OrbitCatalog
          └─> theory/RobDefs ─┬─> theory/RCores ─┐
                              └─> tools/MaskGeneric ─┬─> tools/MaskCores (+RCores)
                                                    └─> tools/CovGeneric (+OrbitCatalog)
tools/MaskGeneric + theory/RCores ─> php54/PHPFast ─┬─> php54/PHPBase (generated)
                                                    ├─> php54/PHPCat (+MaskCores) ─> php54/PHPCatMain (generated)
                                                    └─> php54/CovPHP (+MaskCores, CovGeneric) ─> php54/CovMain (generated)
PHPBase + PHPCatMain + CovMain + inherited/AuditReduction ─> php54/Final
tests/*: AuditBase (PHPBase), AuditCat (PHPCatMain), AuditCov (CovMain, PHPCatMain), AuditLibrary (Final),
         ControlsBase (PHPBase), ControlsCat (PHPCatMain), ControlsCov (CovMain),
         ControlsBasePositive / ControlsCatPositive / ControlsCovPositive (same imports; derived positive-only modules)
```

## What can be reused independently

| to reuse | import | brings in | PHP content |
|---|---|---|---|
| Lemma R-cores (F1, F2, A, R, R₀); non-vacuous use needs a finite default cover, i.e. a finite variable set | `RCores` | `RobDefs`, upstream | none |
| mask witness checking, `Covered` enumeration | `MaskGeneric` | `RobDefs`, upstream | none |
| R-cores from enumerations (negative defaults) | `MaskCores` | + `RCores` | none |
| UP-trace checking, coverage-DAG verifier (finite exhaustive variable list; fixed-width encoding) | `CovGeneric` | + `MaskGeneric`, `OrbitCatalog` chain (inherited `Sem`, renaming) | none in definitions. `OrbitCatalog` contains PHP-grid lemmas that are imported but not needed by `CovGeneric` |
| PHP(5,4) instance | `PHPFast`, `PHPCat`, `CovPHP` | the above | yes |

Known coupling:
- The generic files use the namespace `PEqualNP.Outside.L_pcx_726`, the upstream task's helper namespace, for historical reasons.
- `CovGeneric` depends on the release's `Sem` and `Renaming` through `OrbitCatalog`. A standalone library would move `Sem` and `Renaming` into a lower module.
- Neither change was made, so that the verified sources stay byte-identical.

## Upstream boundary

Only these upstream names are used: `PEqualNP.ProofComplexity.{Clause, Literal, PHP}` and `PEqualNP.Search.{UPForces, IsRUP, IsRUPRun, negLit}` (exact names as in the pinned `PEqualNP.Defs`). The research definitions (`RobS`, `Sem`, `CovSpec`, `CovOK`, …) are not available in the PequalNP statement environment. Report §16 discusses what that means for possible future task statements.
