# Reproducing the audited theorem

## Environment and scope

Use Python 3.10 or newer, Git, elan, and internet access for the initial toolchain/dependency downloads. The audit and release smoke check used Windows x86-64. The driver uses portable Python and is designed for Linux/macOS as well, but those operating systems were not tested in this preparation. Network access is not needed after dependencies and the cache are installed.

Run the commands below from the extracted `rup-minimum-lb8` directory. The driver resolves files relative to its own location, so subsequent calls can also use an absolute script path from another working directory. Use `python3` instead of `python` if that is how Python is installed. This guide's `python` commands work in PowerShell and POSIX shells.

Pins: Lean `leanprover/lean4:v4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All nine dependency revisions are recorded in [PROVENANCE.json](PROVENANCE.json) and [lean/lake-manifest.json](lean/lake-manifest.json). The observed Windows Lean binary reported commit `611c117bfaf7`.

## 1. Install elan and the pinned Lean toolchain

If elan is already installed, skip its installation. The following installers are provided by the [official elan project](https://github.com/leanprover/elan). Downloading and installing tools is a reproducer's explicit action; the release driver does not do it.

Windows PowerShell, from a directory outside the release:

```powershell
Invoke-WebRequest https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1 -OutFile elan-init.ps1
powershell -NoProfile -ExecutionPolicy Bypass -Command "& '.\elan-init.ps1' -NoPrompt 1 -DefaultToolchain none"
```

Linux/macOS shell, outside the release:

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
sh elan-init.sh -y --default-toolchain none
```

Open a new terminal so elan is on PATH. Then:

```text
elan toolchain install leanprover/lean4:v4.36.0
```

The elan installer itself is a tool distribution mechanism, not a pinned part of the mathematical proof. Its source can be inspected before execution. No default toolchain change is required: `lean/lean-toolchain` selects the version.

## 2. Verify sources, obtain dependencies and download the cache

From the extracted release root:

```text
python tools/reproduce.py verify
cd lean
lake exe cache get
lean --version
cd ..
python tools/reproduce.py verify
```

Lake resolves the dependencies from the shipped manifest and downloads the pinned Mathlib cache. **Do not run `lake update`.** Do not build the default project target: the unchanged upstream `lakefile.toml` also declares targets outside this source-only release. Our ordered driver builds exactly the included proof closure, not those unrelated targets. The post-download manifest check detects any change to the pinned configuration.

Allow substantial free disk space for Lean, Git dependency checkouts and Mathlib's cache; official PequalNP onboarding estimates about 10 GB for Lean with Mathlib. The ZIP does not contain those dependencies. Setup time and download size are separate from the audit's 77-minute proof-compilation measurement.

## 3. Build all 245 modules

Optional inexpensive smoke check (the two definitions only; not the theorem):

```text
python tools/reproduce.py build --stop 2 --timeout 60 --budget 120
```

Full build, with a two-hour compile-loop budget and five minutes per module:

```text
python tools/reproduce.py build --timeout 300 --threads 2 --budget 7200
python tools/reproduce.py check --timeout 120 --threads 2
```

Alternatively, run the bounded default repeatedly until it reports all 245 modules complete:

```text
python tools/reproduce.py build
```

Each default invocation spends at most 600 seconds in the compilation loop, with at most 300 seconds per module. Environment checks add overhead before that budget. A module started near the end of the total budget gets the shorter remaining timeout. A timeout stops immediately; already recorded successful modules can be reused on the next invocation. Increase the per-module timeout explicitly if a slower machine repeatedly cannot complete one module. Do not interpret a timeout as a false mathematical claim.

Compilation order is the two definition modules (`ProofComplexity`, then `SearchRUP`), followed by the 243 names in [compile-order.json](compile-order.json), ending at `CertifiedEight`. The driver checks that each research import is earlier in the order. It invokes the pinned Lean binary directly, with `--threads=2`, a source root (`-R`), an output file (`-o`), and an explicit `LEAN_PATH` containing only this build's outputs and the pinned dependency library directories. The checkout's unrelated project oleans and inherited `LEAN_PATH` are not used.

## 4. Statement and axiom verification

The `check` phase requires a completed 245-module build. It generates two temporary modules under `build/statement/`. The first imports only the original definitions and elaborates:

```lean
¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
  IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7
```

The second imports that statement and `CertifiedEight`, applies `php54_ge8`, checks `php54_length_ge8`, and prints the axiom dependencies of the two final theorems and the statement bridge. It requires all three reports to contain exactly `propext`, `Classical.choice`, and `Quot.sound`. Read `build/logs/ReleaseCheck.log` for the statement check and `build/logs/CertifiedEight.log` for the original final assembly's reports. The build driver also rejects nonstandard axioms in any printed module report and the usual Lean warning for a declaration using `sorry`.

These temporary statement checks are reproduction scaffolding, not additional audited mathematical source modules. They are not included in the release ZIP. The final theorem remains the unchanged one in `CertifiedEight.lean`.

## Outputs, failures and resume

The driver writes only under `build/`: `olean/`, `logs/`, `progress.json`, and the optional statement checks. It does not edit any source, dependency, or manifest. Setup by Lake writes its own `lean/.lake/` directory. Neither generated directory is in the public ZIP.

Exit 0 means the requested phase completed. A `build --stop 2` success is explicitly only a two-module check. Exit 2 means the compile-loop budget ran out before another module could start. Exit 1 includes compiler failure, timeout, missing dependencies, integrity errors or unexpected axioms; consult the named log and error. No later module is attempted after a failure. The direct Lean process is killed on timeout or keyboard interruption; these source files contain no commands that launch child build processes.

Successful modules are reused only if the stored source, olean and log hashes agree and the build identity is unchanged. That identity includes the Lean binary hash, all source hashes, configuration, driver hash and dependency location. The first invalid module invalidates all downstream completion records. If the identity changes, use a fresh extraction instead of carrying stale outputs across environments. Resuming does not independently replay the kernel for reused modules; a fresh extraction and full build does.

The driver verifies the Git commit and tracked-source cleanliness of each dependency. Prebuilt dependency oleans remain trusted cache inputs, as in the independent audit. It does not independently prove that an arbitrary external cache was built from those sources. For audit comparison or an inexpensive local smoke test, `--dependency-root PATH` can explicitly select an existing read-only pinned cache; this is optional, never an implicit dependency on the author's machine.

Resource policy: one Lean process at a time, at most two Lean threads. There is no portable hard RAM limit in this driver; use OS/container limits if required. Observed audit peak working set was 2,062 MB per process; allow headroom. The independent full sequential build took 4,612.91 seconds. The 6.35-second final-module build and 557-second sampled `leanchecker` campaign are separate measurements. Cache download and optional negative controls are not part of that total.

## What was tested during earlier publication preparation

The observations below belong to the preserved earlier preparation. This separate citation revision runs source/archive/documentation integrity checks only, with no Lean compilation. “Independent” in historical build descriptions means a separate AI-assisted environment, not human academic peer review or a proof-independent auditor. Claude also mechanized the inherited first-clause reduction; see [ATTRIBUTION_CORRECTION.md](ATTRIBUTION_CORRECTION.md).

All released source hashes and dependency ordering were rechecked. A bounded fresh build of the two original definition modules exercised this new driver using the existing pinned cache; the resume path was checked separately. The generated statement and axiom checks also passed using explicit read-only reuse of the audit's research oleans. An initial 60-second loading attempt timed out; one retry capped at 120 seconds succeeded, with the statement module taking 2.443 seconds and the application/axiom module 6.596 seconds. These are cached-artifact workflow checks, not fresh compilation of the research proof. The full 245-module compilation was **not repeated** for this documentation-only release. Its full-proof evidence is the independent audit of byte-identical mathematical sources. A fresh-machine dependency download and a complete run of the new driver remain reproducer checks, not observations claimed here. See the internal publication checklist for precise local smoke results.

The full seven-document audit and deliberately corrupted controls are not shipped. [INDEPENDENT_AUDIT_SUMMARY.md](INDEPENDENT_AUDIT_SUMMARY.md) reports their results and limits. Reproducing the theorem from this package does not require those files, the old Python checker, historical logs, or any absent research script.
