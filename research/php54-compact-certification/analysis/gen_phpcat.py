"""Generate lean/PHPCatMain.lean: RobS (insert C (PHP 5 4)) 5 ∅ for the nine catalog
representatives via one shared chunked enumeration + Lemma R-cores escapes.

Python is only a build tool (chunk split, untrusted hints, release-text extraction,
expected-result precheck); soundness comes from the Lean kernel. Deterministic.

Usage:
  python -B gen_phpcat.py build [LIMIT=2000]      -> lean/PHPCatMain.lean
  python -B gen_phpcat.py probe K                 -> lean/CatProbeK<K>.lean (one declaration)
"""
import json, re, sys
from pathlib import Path
from gen_phpbase import (M20, ROWS, freeM, bnz, bsub, unitRows, colsProp, stepF,
                         clauseP, rob0F, falsB)

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'lean' / 'php54'
from _paths import release_dir
REL = release_dir()
NAMES = ['L1', 'D2', 'D3', 'D4', 'D5', 'D6', 'D7', 'D8', 'D9']
FILES = {'L1': 'KernelLearned1Data.lean', **{f'D{i}': f'KernelDominance{i}Data.lean' for i in range(2, 10)}}

# ---- release texts (verbatim)
FIRST = {}
for n in NAMES:
    m = re.search(r'(?m)^def first : Clause \(Fin 5 × Fin 4\) := (\{.*\})$', (REL / FILES[n]).read_text(encoding='utf-8'))
    FIRST[n] = m.group(1)
REMAINING_LINE = re.search(r'(?m)^def remainingReps : Finset \(Clause \(Fin 5 × Fin 4\)\) := .*$',
                           (REL / 'CertifiedEightReduction.lean').read_text(encoding='utf-8')).group(0)
LIT = re.compile(r'\(\((\d),(\d)\),(true|false)\)')
def lits(text): return [((int(p), int(h)), b == 'true') for p, h, b in LIT.findall(text)]
def masks(ls): return (sum(1 << (4*p+h) for (p, h), b in ls if b), sum(1 << (4*p+h) for (p, h), b in ls if not b))
CL = {n: lits(FIRST[n]) for n in NAMES}
CM = {n: masks(CL[n]) for n in NAMES}
cores_json = json.loads((HERE / 'cores.json').read_text())
VAR = lambda s: 4 * int(s[1]) + int(s[2])
CORES = {n: [sum(1 << VAR(v) for v in core) for core in cores_json[n]] for n in NAMES}

# ---- exact mirrors of MaskCores.unitOne and PHPCat definitions
def unitOne(c, U):
    fp, fn = freeM(c[0], U[1]), freeM(c[1], U[0])
    if fn == 0 and bnz(fp) and fp & (fp - 1) == 0: return (U[0] | fp, U[1])
    if fp == 0 and bnz(fn) and fn & (fn - 1) == 0: return (U[0], U[1] | fn)
    return U
def passX(c, f, U):
    for _ in range(f): U = colsProp(unitRows(unitOne(c, U)))
    return U
def stepX(c, H, v): return passX(c, 2, (H[0], H[1] | (1 << v)))
def witX(c, M, U): return rob0F(M, U) and clauseP(U, c)
def directX(c, M): return falsB(M, c) or any(falsB(M, r) for r in ROWS)
def leafX(c, cores, M, H):
    return witX(c, M, H) or witX(c, M, passX(c, 3, H)) or directX(c, M) or any(bsub(m, M[1]) for m in cores)
def leafE(c, M, H): return witX(c, M, H) or witX(c, M, passX(c, 3, H)) or directX(c, M)
SPEC = [(CM[n], CORES[n]) for n in NAMES]
def leafCat(M, H): return all(leafX(c, cores, M, H) for c, cores in SPEC)

def enum(leaf, step, vs, k, S, H, stats):
    if not vs or k == 0:
        stats['leaves'] += 1
        if not leaf(S, H): stats['FAIL'] += 1
        return
    v = vs[0]
    enum(leaf, step, vs[1:], k, S, H, stats)
    enum(leaf, step, vs[1:], k - 1, (S[0], S[1] | (1 << v)), step(H, v), stats)

def escapes(n):
    """Mirror of escAllB: per core list (vars in index order) and each n in it."""
    c, total = CM[n], {'leaves': 0, 'FAIL': 0, 'enumerations': 0}
    for m in CORES[n]:
        bl = [v for v in range(20) if m >> v & 1]          # negative literals ¬x_v
        for vn in bl:
            R = (1 << vn, sum(1 << v for v in bl if v != vn))
            L0 = [v for v in range(20) if v != vn]
            total['enumerations'] += 1
            enum(lambda M, H: leafE(c, M, H), lambda H, v: stepX(c, H, v), L0, 5 - len(bl), R, R, total)
    return total

def spec_text():
    items = [f'(({c[0]}, {c[1]}), [{", ".join(map(str, cores))}])' for c, cores in SPEC]
    return 'def catSpec : List ((ℕ × ℕ) × List ℕ) :=\n  [' + ',\n   '.join(items) + ']\n'

def leaves(n, k): return 1 if n == 0 or k == 0 else leaves(n - 1, k) + leaves(n - 1, k - 1)

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'build'
    P = 'Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true)'
    head = '''import PHPCat

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

'''
    if mode == 'probe':
        K = int(sys.argv[2])
        out = LEAN / f'CatProbeK{K}.lean'
        out.write_text(head + spec_text() + f'''
theorem probe_cov : {P} vars54 {K} (0, 0) :=
  covered_of_enum iv54 (leafCat catSpec) stepF vars54 {K} (0, 0) (0, 0) (by decide +kernel)

end PEqualNP.Outside.L_pcx_726
''', encoding='utf-8')
        print('wrote', out); return

    LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    stats = {'leaves': 0, 'FAIL': 0}
    enum(leafCat, stepF, list(range(20)), 5, (0, 0), (0, 0), stats)
    esc = {n: escapes(n) for n in NAMES}
    lines, chunks, combos = [], [], []
    def gen(d, k, S, H):
        nm = f'm_{d}_{k}_{S[1]}'
        if leaves(20 - d, k) <= LIMIT:
            chunks.append(leaves(20 - d, k))
            lines.append(f'theorem {nm} : {P} (vars54.drop {d}) {k} ({S[0]}, {S[1]}) :=\n'
                         f'  covered_of_enum iv54 (leafCat catSpec) stepF _ {k} ({S[0]}, {S[1]}) ({H[0]}, {H[1]})\n'
                         f'    (by decide +kernel)\n')
            return nm
        S2 = (S[0], S[1] | (1 << d))
        a = gen(d + 1, k, S, H)
        b = gen(d + 1, k - 1, S2, stepF(H, d))
        combos.append(nm)
        lines.append(f'theorem {nm} : {P} (vars54.drop {d}) {k} ({S[0]}, {S[1]}) := by\n'
                     f'  rw [drop54c {d} (by decide +kernel)]\n'
                     f'  exact covered_cons iv54 _ _ _ {k - 1} ({S[0]}, {S[1]}) ({S2[0]}, {S2[1]})\n'
                     f'    (by decide +kernel) {a} {b}\n')
        return nm
    root = gen(0, 5, (0, 0), (0, 0))
    body = [spec_text(), '\n'.join(lines),
            f'theorem cat_cov : {P} vars54 5 (0, 0) := by simpa using {root}\n']
    for n in NAMES:
        c, cores = CM[n], CORES[n]
        esc_term = f'(escAllB iv54 (leafE ({c[0]}, {c[1]})) (stepX ({c[0]}, {c[1]})) vars54 5\n      ([{", ".join(map(str, cores))}].map coreOfMask))'
        body.append(f'theorem esc_{n} : {esc_term} = true := by decide +kernel\n')
        cl_list = '[' + FIRST[n][1:-1] + ']'
        body.append(
            f'/-- Release `{FILES[n].replace("Data.lean", "")}.first`, statement form of the release. -/\n'
            f'theorem rob5_{n} : RobS (insert ({FIRST[n]} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=\n'
            f'  rob5_cat catSpec _ {cl_list} (by decide +kernel) (by simp)\n'
            f'    ({c[0]}, {c[1]}) (by decide +kernel) [{", ".join(map(str, cores))}] (by decide +kernel)\n'
            f'    (by decide +kernel) cat_cov esc_{n}\n')
    rcases = ' | '.join(['rfl'] * 8)
    body.append(f'''/-- Verbatim copy of the release definition (CertifiedEightReduction). -/
{REMAINING_LINE}

/-- Same statement as the release's `remaining_roots`. -/
theorem remaining_roots_compact : ∀ C ∈ remainingReps, RobS (insert C (PHP 5 4)) 5 ∅ := by
  intro C member
  simp only [remainingReps, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with {rcases}
  · exact rob5_D2
  · exact rob5_D3
  · exact rob5_D4
  · exact rob5_D5
  · exact rob5_D6
  · exact rob5_D7
  · exact rob5_D8
  · exact rob5_D9

/-- Verbatim body of the release's `KernelLearned1.first`. -/
def learnedFirst : Clause (Fin 5 × Fin 4) := {FIRST['L1']}

theorem learned_first_compact : RobS (insert learnedFirst (PHP 5 4)) 5 ∅ := rob5_L1
''')
    hdr = f'''import PHPCat

/-!
GENERATED by analysis/gen_phpcat.py (LIMIT={LIMIT}). Do not edit by hand.
Independent study (Claude), 2026-12-03. Nine catalog representatives of the released
lower-eight proof (statements and clause texts copied from the frozen v1.0.0 sources)
via one shared kernel enumeration ({len(chunks)} chunks, max {max(chunks)} leaves,
{len(combos)} combination steps) and Lemma R-cores escapes.
Python precheck (prediction only): main {stats};
escapes {{{", ".join(f"{n}: {esc[n]['enumerations']} enum / {esc[n]['leaves']} leaves / {esc[n]['FAIL']} fail" for n in NAMES)}}}.
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

'''
    out = LEAN / 'PHPCatMain.lean'
    out.write_text(hdr + '\n'.join(body) + '\nend PEqualNP.Outside.L_pcx_726\n', encoding='utf-8')
    print('main', stats, 'escapes', esc, 'chunks', len(chunks), 'max', max(chunks), 'combos', len(combos),
          'bytes', out.stat().st_size)

if __name__ == '__main__':
    main()
