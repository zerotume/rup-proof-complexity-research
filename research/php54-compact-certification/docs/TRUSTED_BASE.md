# Trusted computing base

*Revised for v2.0.0-rc1 (audit finding F10). The earlier statement that tool errors "can only cause rejection" was too strong; see "What each kind of error can do" below. Revised for v2.0.0-rc2: upstream status (re-audit N01) and the log-interpretation row (N02, N03). Revised for v2.0.0: the upstream observation in §3 is updated; the analysis is otherwise unchanged. The final independent review's optional wording refinement for layer 2 (erroneous generated data can also be a different valid encoding) is recorded in the release notes and not applied here.*

## 1. Logical trust: what must be correct for the theorem to hold

The final theorem, `PEqualNP.Outside.L_pcx_726` (modular name `php54_ge8_compact`), holds if:

1. **The Lean 4.36.0 kernel** checks the proof terms correctly. This includes its built-in GMP acceleration of `Nat` operations, on which `decide +kernel` relies for every Bool check here.
2. **The axioms** `propext`, `Classical.choice`, `Quot.sound` are accepted.
   - Every audited declaration reports only these.
   - Closure walks covered every constant under the final theorem: 7,297 (Claude) and 7,282 (Codex). The counts differ because the tools differ.
3. **The statement means what is intended.**
   - It uses the upstream PequalNP definitions `PHP`, `Clause`, `IsRUP`, `IsRUPRun`, `UPForces`, `negLit` from `PEqualNP.Defs` at the pinned commit, and nothing in this package redefines them.
   - The exact posted statement of task L-pcx-726 was elaborated separately and matched, in Step 4 and in Codex's audit.
4. **Mathlib** at commit `fc4f59e5…` is used for its definitions (`Finset`, `Equiv.Perm`, …).
   - Its proofs are checked by the same kernel when Mathlib is built.
   - This package used prebuilt Mathlib outputs.

**Elaborator, not kernel.**
- Tactics such as `simp`, `omega` and `decide` run in the elaborator, but the terms they produce are kernel-checked.
- `native_decide` and `Lean.ofReduceBool`, which would trust the compiler, are not used.
- There is no `sorry`, no custom axiom, no `extern`, and no unsafe or partial user declaration. Compiler-generated `_unsafe_rec` helpers exist, but Codex's audit confirmed that none is in any logical dependency closure.

**Inherited proofs**, kernel-checked here like everything else:
- the L_meta_9208 robustness theory;
- the v1.0.0 support modules (`lean/inherited/`, byte-identical to the frozen release);
- the reduction `AuditGlue.php54_ge8_conditional`.

**Second kernel implementation.** Codex's audit replayed the full modular theorem `php54_ge8_compact` and its exported dependency closure (7,534 declarations) with the independent checker Nanoda 0.4.17 (see [VERIFICATION.md](VERIFICATION.md)). This reduces, but does not remove, reliance on the Lean kernel:
- the exporter, Nanoda's own implementation and the binaries' supply chain are further assumptions;
- the Nanoda binary was not rebuilt from source;
- the integrated single-file submission was not replayed by Nanoda. It is supported by Lean compilation, `leanchecker` replays and its audited byte identity.

## 2. Untrusted components, and what each kind of error can do

The verified checkers follow the pattern **untrusted proposer, trusted checker**. The guarantee of that pattern is narrow. An untrusted proposer cannot establish a *false proposition* through a *sound, checked bridge*. It does not follow that every tool error is harmless.

| layer | components | what an error can do | what guards it |
|---|---|---|---|
| 1. logical soundness of the checker theorems | `rob_cores`, `covered_of_enum`, `chk_sound`, `seg_sound`, … | an unsound theorem would break the guarantee; this layer is part of the logical trust in §1 | kernel checking, the axiom reports, Nanoda replay of the modular result |
| 2. executable certificate representation | generators (`analysis/*.py`), extracted data (`cov_nodes.json`, `cores.json`), certificate digits, untrusted Lean proposers (`stepF`, `passF`, `unitRows`, `colsProp`, `stepX`, `passX`, `unitOne`, hint functions) | wrong data can only make a kernel-evaluated Bool check return `false`, so compilation fails. It cannot make a checked bridge prove a false statement | soundness theorems of layer 1 |
| 3. statement selection | which theorem is called "the result"; `submission/statement.txt`; the posted task statement | a tool could select, print or report the wrong proposition, e.g. a weaker one | the exact statement is elaborated and compared separately (`AuditBase`/`AuditCat` `#check` output is pinned in `tools/expected_results.json`); Nanoda statement inspection |
| 4. artifact assembly | `tools/assemble.py` | an assembler could drop, weaken or substitute declarations and still produce a file that compiles | the assembled file is compiled and audited as a whole: statement match, axiom closure, inherited-fidelity and structural comparisons. Its SHA-256 is recorded and re-derived |
| 5. log interpretation | `tools/logcheck.py`, `tools/build.py`, `tools/check_logs.py` | a parser can say PASS incorrectly. This happened: the original harness accepted unrelated errors in negative controls and incomplete axiom logs (audit findings F01, F02); the rc1 checker still accepted empty axiom-list elements and unexpected informational diagnostics (re-audit N02, N03) | corrected checker with an explicit expectation file, a strict axiom-list grammar, pinned warnings and adversarial regression tests (`tools/tests/`); independent log validation by the audits. `check_logs.py` re-validates log content; it does not authenticate the hashes recorded in a build report |
| 6. completeness of verification coverage | the module list, the selection logic, the expected-results specification | a step can be omitted, e.g. an empty or wrong module selection reported as success (F09), or an expected report missing from the specification | selection validation; every expectation bound to its source SHA-256; totals (108 + 8 reports, 26 negatives) checked |
| 7. integrity of reported results | `experiments/*.json`, this documentation, the report | a transcription error can misstate a result | machine-readable records, manifests, independent audit |

Layers 3–7 are not covered by any kernel theorem. They are engineering controls, and their failures can mislead a reader without making the theorem false. Conversely, the theorem's validity does not depend on them.

## 3. Verification scope

- **Upstream acceptance** requires the authoritative PequalNP checker (`checklemma` in its full-Mathlib environment). That check did not complete locally because of memory limits. It ran upstream and **accepted** the submitted commit `dd95cb6a` (checker exit 0; official verdict posted 2026-12-04 11:27:57 UTC, last observed 2026-12-06 23:58 UTC; [`upstream_status_2026-12-06T2358Z.json`](../verification/upstream_status_2026-12-06T2358Z.json)). That verdict is a further mechanical check of the single submitted file and its posted statement in the project's own environment. It is not human review and not a judgement on this release's other content. The pull request is not merged; the project's default branch holds a different file at the unit path, which this release does not use.
- **`leanchecker` replay** of the submission module passed twice: in Step 4 and in Codex's audit. `leanchecker` uses Lean's own kernel implementation, not an independent one.
- **No human peer review** has taken place. The audits were performed by AI systems.
