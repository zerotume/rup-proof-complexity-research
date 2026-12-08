"""Location of the frozen v1.0.0 release sources read by the extraction scripts.

Set RUP_V1_RELEASE_DIR to the directory `research/php54-lower-bound-8/research/rup-minimum`
of the v1.0.0 release of the RUP proof-complexity research archive (it contains
KernelCoverageNode*.lean, KernelCoverageData.lean, KernelLearned1Data.lean,
KernelDominance{2..9}Data.lean and CertifiedEightReduction.lean). The scripts only read it.
"""
import os
from pathlib import Path


def release_dir() -> Path:
    p = os.environ.get('RUP_V1_RELEASE_DIR')
    if not p:
        raise SystemExit('RUP_V1_RELEASE_DIR is not set; see analysis/_paths.py')
    d = Path(p)
    if not (d / 'KernelCoverageData.lean').exists():
        raise SystemExit(f'{d} does not look like the v1.0.0 rup-minimum source directory')
    return d
