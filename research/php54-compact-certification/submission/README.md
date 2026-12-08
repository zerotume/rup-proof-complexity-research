# Submitted single-file artifact (L-pcx-726)

`L_pcx_726.lean` is byte-for-byte the file submitted to the PequalNP project. Do not edit it.

| property | value |
|---|---|
| upstream path | `lean/PEqualNP/Outside/L_pcx_726.lean` |
| size | 240,440 bytes; UTF-8, LF, no BOM |
| SHA-256 | `5d320dfb018db078c3fb66daad53cbe117fb38a8fa9a0944a31a0ea1a240320d` |
| Git blob | `f06e9f469440d11ed59e19f533efd027990712ef` |
| submitted commit | `dd95cb6ad02ebb38191952e1fee5c760b727a548` (pull request #164821, opened 2026-12-03 22:03 UTC) |
| imports | `Mathlib.Tactic`, `PEqualNP.Defs` |
| final theorem | `PEqualNP.Outside.L_pcx_726`, statement exactly as posted (`statement.txt`) |

**Upstream status (current, last observed 2026-12-06 23:58 UTC; [record](../verification/upstream_status_2026-12-06T2358Z.json); unchanged since the observation of 05:56 UTC, [record](../verification/upstream_status_2026-12-06.json)):**
- **Authoritative checker: ACCEPTED (checker exit 0)** for commit `dd95cb6ad0`, posted by the project's GitHub App (`pequalnp-lander-20`, owned by `open-goat`) on 2026-12-04 at 11:27:57 UTC: [verdict](https://github.com/open-goat/pequalnp-proofs/pull/164821#issuecomment-7410133557), [workflow run](https://github.com/open-goat/pequalnp-proofs/actions/runs/47214188423) completed with success. The same result was observed independently by Codex's re-audit (2026-12-06 05:07 UTC).
- **Task status:** L-pcx-726 is listed as `checked` on the project's public task-status endpoint, not as an open gap.
- **Pull request #164821:** open, **not merged**. Merger is a separate maintainer step. The project's default branch holds a *different* file at this upstream path (36,489 bytes, SHA-256 `afc00bb1…`, landed 2026-12-05; observed 2026-12-07 01:53 UTC). It is not this file and is not used or evaluated here.
- **Contribution-credit registration:** not confirmed; no contributor or credit record was observed.
- The head commit shows no check runs or commit statuses; this does not negate the separately posted verdict.
- Acceptance is a mechanical verdict on this file and its posted statement. It is not human peer review and says nothing about novelty or about the rest of this release.

*Historical observations, unchanged:* 2026-12-04 01:48 UTC (author system) and 03:28 UTC (independent audit): PR open, not merged, no check runs or statuses reported; at that time acceptance was not established ([`audit_upstream_status.json`](../verification/audit_upstream_status.json)).

**Provenance.** `tools/assemble.py` produced the file deterministically from the modular sources in `lean/`. Its mechanical transformations are:
- removing imports, comments and `#print` diagnostics;
- nesting the inherited namespaces under the task namespace;
- wrapping each of this study's files in a section;
- replacing the proof of the inherited `sem_leaf` with a direct proof of the same statement, which removes the inductive type `Cover`;
- pruning to the declaration closure of the final theorem (`closure.txt`): 445 of 549 declarations kept.

Reassembling from this package reproduces the SHA-256 above.

**Checks performed on this exact file:**
- compiled twice by the author system (137.7 s, 156.6 s; peak ≈ 2.6 GB) and once in Codex's independent audit (151.6 s);
- `leanchecker` replay: exit 0;
- axiom closure: only `propext`, `Classical.choice`, `Quot.sound`;
- posted statement elaborated separately and matched;
- inherited declarations faithful: 115 types, 29 bodies;
- the unmodified project guard printed `GUARD OK: gap` and `GUARD OK: imports`.

The authoritative project checker did not complete locally because of memory limits; it completed upstream and accepted the file (above).
