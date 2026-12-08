# Reproduction guide

All commands run from the package root. Python ≥ 3.10 with no third-party packages is required.

## 1. Integrity (seconds)

```
python -B tools/verify_manifest.py
```

This checks every file against `SHA256SUMS.txt`. It reports changed, missing or unlisted files, malformed or duplicate entries, and unsafe paths. Generated directories (`build/`, `__pycache__/`) are reported separately; `--strict` makes their presence an error.

## 2. Pinned upstream environment (once; network; several GB of disk)

The Lean sources depend on PequalNP's definitions at the pinned base commit, and on Mathlib at the commit it names.

```
git clone https://github.com/open-goat/pequalnp-proofs
cd pequalnp-proofs
git checkout 78dff053e9b53225ed8566c6a89ad8d5814d41af
cd lean
lake exe cache get                      # prebuilt Mathlib at fc4f59e5…
lake build PEqualNP.Defs.SearchRUP PEqualNP.Defs.ProofComplexity
```

These are the standard upstream steps. The local verification of this package reused an existing pinned Mathlib cache and a from-source build of the 94 pinned definition modules. The commands above were not re-executed on a clean machine for this package.

## 3. Test the build harness (seconds; no Lean needed)

```
python -B -m unittest discover -s tools/tests -v
```

This runs 57 regression tests of the log interpretation, module selection and manifest checks (audit findings F01, F02, F09, F15; re-audit findings N02, N03). Optionally, with a Lean 4.36.0 binary (core Lean only, about 30 s), run 14 more tests that compile tiny fixture files with a real compiler:

```
RUP_TEST_LEAN=<path to lean binary> python -B tools/tests/test_lean_fixtures.py
```

## 4. Build and check the modular development (≈ 8–15 min; peak ≈ 2.3 GB)

The 2026-12-05 run (v2.0.0-rc1; the Lean sources are unchanged since) took 464 s of compilation on a 16 GB machine; a cold first import accounted for about 2.5 minutes of that.

```
python -B tools/build.py --plan                                    # show the 29 selected modules
python -B tools/build.py --upstream-lean <path>/pequalnp-proofs/lean --out <new empty directory>
```

Modules are compiled one at a time in dependency order, each with a timeout and a peak-memory cap. The script refuses to start a module below 1,500 MiB free and stops if host free memory falls below 500 MiB.

Each module's outcome is judged against [`tools/expected_results.json`](../tools/expected_results.json). Every entry there is bound to the SHA-256 of its source file, and a changed source is reported as a stale expectation rather than checked.
- **Library and audit modules (23):**
  - exit code 0, no errors and no `sorry`;
  - the `.olean` is produced;
  - exactly the expected, ordered, fully qualified `#print axioms` reports appear (108 in total, 33 of them in `AuditLibrary`), each using only `propext`, `Classical.choice`, `Quot.sound`;
  - the `#check` output of `AuditBase`/`AuditCat` equals the recorded statements;
  - warnings: exactly the 52 recorded linter warnings (14 modules), matched by position, code and full text; any other warning fails.
- **Negative-control modules (3):**
  - exit code exactly 1;
  - exactly one error per negative control (4, 3 and 19), at the recorded line and column, inside the named declaration;
  - each error states that `decide` proved the recorded proposition false;
  - no other diagnostic and no other output.
  - A non-zero exit code alone never counts as a successful rejection.
- **Positive-control modules (3):** derived by `tools/derive_positive_controls.py`. They compile cleanly, with no warning, and print 1 + 1 + 6 = 8 axiom reports.
- **All modules:** Lean 4.36.0 prints informational output (`#check`, `#print axioms`) without a position prefix. Every unprefixed line must be a recorded `#check` line or a well-formed axiom report (`'name' depends on axioms: [a, b, c]`, possibly wrapped after a comma, or `'name' does not depend on any axioms`); empty brackets, empty elements, stray separators or tokens are malformed. Any diagnostic with an `info` header, which Lean does not produce, fails the check.

Unknown module names, an empty selection (`--only`, `--skip-tests`), a non-empty output directory (unless `--reuse-out`) and a Lean binary of another version (including one passed with `--lean`) are rejected before Lean runs. Results go to `<out>/build_report.json`, with one log per module. `python -B tools/check_logs.py <out>` re-validates the content of an existing build's logs; it does not authenticate the hashes recorded in that build's report.

Notes:
- Memory monitoring is implemented for Windows and Linux. Only the Windows path has been run.
- Clean-machine setup (section 2) and Linux have not been independently tested.
- `PHPBase` and `PHPCatMain` need up to ≈ 2.3 GB; `CovMain` ≈ 2.2 GB.

## 5. Regenerate the certificates (≈ 10 s; optional)

The extraction scripts read the frozen v1.0.0 release sources. Download the v1.0.0 source archive and point `RUP_V1_RELEASE_DIR` at its directory `research/php54-lower-bound-8/research/rup-minimum`. Then:

```
cd analysis
python -B gen_phpbase.py 2000 5          # -> lean/php54/PHPBase.lean
python -B gen_phpcat.py build 1000       # -> lean/php54/PHPCatMain.lean   (needs RUP_V1_RELEASE_DIR)
python -B cov_extract.py                 # -> analysis/cov_nodes.json      (needs RUP_V1_RELEASE_DIR)
python -B gen_cov.py 500                 # -> lean/php54/CovMain.lean
python -B gen_cov_controls.py            # -> lean/tests/ControlsCov.lean
cd ..
python -B tools/verify_manifest.py       # unchanged files => byte-identical regeneration
```

The generators overwrite the files in place. On Windows the output is byte-identical to the published files; this was verified for all five. On other systems Python writes LF line endings, so raw byte identity with the published (CRLF) files is not expected; compare after converting CRLF to LF (for example, `git diff --ignore-cr-at-eol`). This has not been tested on Linux.

The size table of docs/EXPERIMENTS.md is recomputed by `python -B analysis/size_conventions.py` (needs `RUP_V1_RELEASE_DIR`; optionally `RUP_CONSOLIDATION_FILE`).

The numerical studies are in `analysis/check_cores.py`, `check_lemma_r.py`, `check_lemma_r3.py` and `search_sigma.py`. They run a few minutes each and print the tables of docs/MATHEMATICAL_RESULTS.md §6–7. `check_cores.py` rewrites `cores.json` in the current directory.

## 6. Reassemble the single-file submission (seconds; optional)

```
python -B tools/assemble.py --out build/assembled/L_pcx_726.lean
```

The output must equal `submission/L_pcx_726.lean`:
- SHA-256 `5d320dfb018db078c3fb66daad53cbe117fb38a8fa9a0944a31a0ea1a240320d`;
- 240,440 bytes.

The assembler is untrusted; the assembled file is what Lean checks.

## 7. Compile the single-file submission (optional; ≈ 2.5 min; peak ≈ 2.6 GB)

1. Copy `submission/L_pcx_726.lean` byte-for-byte to `lean/PEqualNP/Outside/L_pcx_726.lean` in the pinned upstream checkout.
2. Build the full `PEqualNP.Defs` umbrella.
3. Compile the file.

The upstream authoritative check (`checklemma`) additionally loads all of Mathlib. On a 16 GB machine it exceeded 5 GB without finishing, so allow considerably more memory than that.

## 8. Independent kernel replay with Nanoda (optional; ≈ 5 s per generic scope, ≈ 2.5 min for the full theorem; peak ≈ 1.8 GB for the exporter)

The Lean 4.36.0 toolchain ships an exporter (`leanexport`, export format 3.1.0) and the independent type checker Nanoda (`nanoda_bin`, embedded version 0.4.17). After step 4, set `LEAN_PATH` to the build's `olean` directory, the pinned definitions and the dependency `.lake/build/lib/lean` directories, then export a module's targets and check them:

```
leanexport RCores -- PEqualNP.Outside.L_pcx_726.rob_forced PEqualNP.Outside.L_pcx_726.forced_of_direct PEqualNP.Outside.L_pcx_726.rob_defaults_direct PEqualNP.Outside.L_pcx_726.rob_cores PEqualNP.Outside.L_pcx_726.rob_cores_root > rcores.ndjson
nanoda_bin rcores.json
```

The configuration `rcores.json` names the export file, uses one thread, permits only `propext`, `Classical.choice` and `Quot.sound` with `unpermitted_axiom_hard_error: true`, enables the `Nat` and `String` extensions, and pretty-prints the targets. The other three scopes and the exact targets are listed in [VERIFICATION.md](VERIFICATION.md), together with the SHA-256 of each audited export.

The exports (11.9–32.7 MB) are not distributed. They can be regenerated: on 2026-12-05 the R-cores export, regenerated from a fresh build, was byte-identical to the audited one, while some `.olean` files were not. The other scopes were not re-exported.

## What a successful reproduction shows, and what it does not

- **It shows** that the Lean kernel of 4.36.0 accepts these sources against the pinned definitions with only the three standard axioms, and that the generated data is reproducible.
- **It does not show** acceptance by the PequalNP project, or independent human review. (The project's own checker accepted the submitted file upstream; that is a separate observation, recorded in [VERIFICATION.md](VERIFICATION.md#current-upstream-status).)
- **It does not change** the mathematical claim, which is only that no RUP refutation of PHP(5,4) has length ≤ 7.
