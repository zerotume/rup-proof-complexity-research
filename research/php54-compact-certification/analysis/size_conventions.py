"""Byte counts of old and new sources under explicit, matching conventions (audit finding F08).

Conventions:
  physical       file size on disk as distributed (some sources use CRLF line endings);
  LF-normalised  the same text with every CRLF replaced by LF.
  (Not computed here: the numeric-encoding length of the coverage certificate, 74,458 decimal digits =
  60,313 record digits + 14,145 table digits, excluding punctuation, verifier, symmetry tables and
  source scaffolding; and the historical comment-stripped count 80,624 B, whose exact procedure was not
  re-established.)
Comparison scopes:
  robustness, old   the ten generated v1.0.0 families KernelBase*, KernelLearned1*, KernelDominance{2..9}*
                    (strategy DAG node proofs and witness data; the inherited robustness theory is NOT included);
  robustness, new   (a) PHP-specific sources PHPFast, PHPCat, PHPBase, PHPCatMain, and
                    (b) the same plus the generic theory and mask layer RobDefs, RCores, MaskGeneric, MaskCores;
  coverage, old     the v1.0.0 family KernelCoverage* (per-node Lean terms; no generic checker existed);
  coverage, new     CovGeneric (verifier) + CovPHP (instance obligations) + CovMain (generated certificate);
  integrated        the earlier conservative single-file consolidation (not distributed; optional input
                    RUP_CONSOLIDATION_FILE) and submission/L_pcx_726.lean.
Inputs: RUP_V1_RELEASE_DIR (see analysis/_paths.py).  Output: analysis/size_conventions.json.
"""
import json, os, re
from pathlib import Path

from _paths import release_dir

PKG = Path(__file__).resolve().parents[1]
OLD_ROB = ['KernelBase', 'KernelLearned1'] + [f'KernelDominance{i}' for i in range(2, 10)]
NEW = {
    'php_robustness': ['lean/php54/PHPFast.lean', 'lean/php54/PHPCat.lean', 'lean/php54/PHPBase.lean',
                       'lean/php54/PHPCatMain.lean'],
    'generic_robustness_theory_and_masks': ['lean/theory/RobDefs.lean', 'lean/theory/RCores.lean',
                                            'lean/tools/MaskGeneric.lean', 'lean/tools/MaskCores.lean'],
    'coverage_verifier_instance_certificate': ['lean/tools/CovGeneric.lean', 'lean/php54/CovPHP.lean',
                                               'lean/php54/CovMain.lean'],
    'coverage_generated_certificate_only': ['lean/php54/CovMain.lean'],
}


def sizes(paths):
    phys = sum(p.stat().st_size for p in paths)
    lf = sum(len(p.read_bytes().replace(b'\r\n', b'\n')) for p in paths)
    return {'files': len(paths), 'physical_bytes': phys, 'lf_normalised_bytes': lf}


def main():
    rel = release_dir()
    out = {'conventions': __doc__.split('Conventions:')[1].split('Inputs:')[0].strip()}
    old = {fam: sizes(sorted(rel.glob(fam + '*.lean'))) for fam in OLD_ROB + ['KernelCoverage']}
    out['old_families'] = old
    out['old_robustness'] = {k: sum(old[f][k] for f in OLD_ROB) for k in ('files', 'physical_bytes', 'lf_normalised_bytes')}
    out['old_coverage'] = old['KernelCoverage']
    new = {k: sizes([PKG / f for f in v]) for k, v in NEW.items()}
    new['robustness_php_plus_generic'] = {k: new['php_robustness'][k] + new['generic_robustness_theory_and_masks'][k]
                                          for k in ('files', 'physical_bytes', 'lf_normalised_bytes')}
    out['new'] = new
    sub = PKG / 'submission' / 'L_pcx_726.lean'
    out['submission'] = sizes([sub])
    cons = os.environ.get('RUP_CONSOLIDATION_FILE')
    out['earlier_consolidation'] = sizes([Path(cons)]) if cons else {'physical_bytes': 19028844, 'note': 'historical figure; file not distributed'}

    def ratio(a, b):
        return round(a / b, 2)
    o_r, o_c = out['old_robustness'], out['old_coverage']
    r = {}
    for conv in ('physical_bytes', 'lf_normalised_bytes'):
        r[conv] = {
            'robustness_old_vs_php_specific': ratio(o_r[conv], new['php_robustness'][conv]),
            'robustness_old_vs_php_plus_generic': ratio(o_r[conv], new['robustness_php_plus_generic'][conv]),
            'coverage_old_vs_verifier_instance_certificate': ratio(o_c[conv], new['coverage_verifier_instance_certificate'][conv]),
            'coverage_old_vs_generated_certificate_only': ratio(o_c[conv], new['coverage_generated_certificate_only'][conv]),
            'integrated_consolidation_vs_submission': ratio(out['earlier_consolidation']['physical_bytes'] if conv == 'physical_bytes'
                                                            else out['earlier_consolidation'].get(conv, out['earlier_consolidation']['physical_bytes']),
                                                            out['submission'][conv]),
        }
    out['ratios'] = r
    out['note'] = ('Ratios compare source text, not proof length in any proof system. The new robustness scope (b) '
                   'includes the generic theory, which the old families do not; the old families rely on inherited '
                   'theory that is excluded from both sides. The historical comment-stripped count 80,624 B of the new '
                   'robustness sources is not used in any ratio here.')
    (PKG / 'analysis' / 'size_conventions.json').write_text(json.dumps(out, indent=1) + '\n', encoding='utf-8', newline='\n')
    print(json.dumps({k: out[k] for k in ('old_robustness', 'old_coverage', 'submission', 'earlier_consolidation', 'ratios')}, indent=1))
    print(json.dumps(new, indent=1))


if __name__ == '__main__':
    main()
