"""Verify the release; compile its unchanged sources in an isolated output directory.

Python 3.10+, standard library only. See REPRODUCIBILITY.md. No network calls,
installation, deletion, source changes, or automatic full build on verification.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT/'build'
OUT = BUILD/'olean'
LOGS = BUILD/'logs'
PIN = 'leanprover/lean4:v4.36.0'
AXIOMS = {'propext','Classical.choice','Quot.sound'}
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return json.loads(p.read_text(encoding='utf-8-sig'))
def fail(message): raise RuntimeError(message)

def verify():
    manifest = read(ROOT/'MANIFEST.json')['sha256']
    for name,h in manifest.items():
        p=ROOT/name
        if not p.is_file() or sha(p)!=h: fail('Manifest mismatch: '+name)
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and not any(x in {'build','.lake','__pycache__'} for x in p.relative_to(ROOT).parts) and p.name!='MANIFEST.json'}
    if actual!=set(manifest): fail('Unlisted or missing public files: '+str(actual.symmetric_difference(manifest)))
    hashes=read(ROOT/'SOURCE_HASHES.json')
    if len(hashes)!=245: fail('Expected 245 audited sources')
    for name,h in hashes.items():
        if sha(ROOT/name)!=h: fail('Audited source mismatch: '+name)
    order=read(ROOT/'compile-order.json')
    names=[Path(p).stem for p in order]
    if len(names)!=243 or len(set(names))!=243: fail('Invalid compile order')
    done={'PEqualNP.Defs.ProofComplexity','PEqualNP.Defs.SearchRUP'}
    for m in names:
        p=ROOT/'research/rup-minimum'/f'{m}.lean'
        for imp in re.findall(r'^import\s+(\S+)',p.read_text(encoding='utf-8-sig'),re.M):
            if not imp.startswith('Mathlib') and imp not in done: fail(f'Unresolved or late import {imp} in {m}')
        done.add(m)
    if set(hashes)!={f'research/rup-minimum/{m}.lean' for m in names}|{f'lean/PEqualNP/Defs/{m}.lean' for m in ['ProofComplexity','SearchRUP']}: fail('Source set differs from order')
    print(f'PASS: {len(manifest)} manifest entries, 245 audited sources, 243-module dependency order.',flush=True)
    return names

def environment(dep_root):
    config=ROOT/'lean'
    if (config/'lean-toolchain').read_text().strip()!=PIN: fail('Toolchain pin mismatch')
    binary=Path(subprocess.check_output(['elan','which','lean'],cwd=config,text=True,timeout=20).strip())
    version=subprocess.check_output([str(binary),'--version'],text=True,timeout=20).strip()
    if 'version 4.36.0' not in version: fail('Wrong Lean: '+version)
    libraries=[str(OUT)]
    dependencies=read(config/'lake-manifest.json')['packages']
    for dep in dependencies:
        path=dep_root/dep['name']
        rev=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True,timeout=20).strip()
        if rev!=dep['rev']: fail('Dependency revision mismatch: '+dep['name'])
        dirty=subprocess.check_output(['git','-C',str(path),'status','--porcelain','--untracked-files=no'],text=True,timeout=20)
        if dirty.strip(): fail('Modified tracked dependency sources: '+dep['name'])
        lib=path/'.lake/build/lib/lean'
        if dep['name']=='mathlib' and not (lib/'Mathlib.olean').is_file(): fail('Missing Mathlib cache; run lake exe cache get')
        # Some manifest packages (notably Cli) have no prebuilt library needed by
        # this import closure. Lean itself rejects any missing required module.
        libraries.append(str(lib))
    env=os.environ.copy(); env['LEAN_PATH']=os.pathsep.join(libraries); env.pop('LEAN_SRC_PATH',None)
    identity=hashlib.sha256((sha(binary)+sha(config/'lean-toolchain')+sha(config/'lakefile.toml')+sha(config/'lake-manifest.json')+sha(ROOT/'SOURCE_HASHES.json')+sha(Path(__file__))+str(dep_root.resolve())).encode()).hexdigest()
    print('Toolchain:',version,flush=True)
    return binary,env,identity

def compile_one(binary,env,module,src,root,timeout,threads):
    dst=OUT/(module.replace('.','/')+'.olean'); dst.parent.mkdir(parents=True,exist_ok=True)
    log=LOGS/(module+'.log'); LOGS.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    with log.open('w',encoding='utf-8') as fh:
        p=subprocess.Popen([str(binary),f'--threads={threads}','-R',str(root),'-o',str(dst),str(src)],cwd=BUILD,env=env,stdout=fh,stderr=subprocess.STDOUT)
        try:
            code=p.wait(timeout=timeout)
        except (subprocess.TimeoutExpired,KeyboardInterrupt):
            p.kill(); p.wait(timeout=10)
            fail(f'Interrupted/timed out: {module}. No success record written; rerun to resume.')
    text=log.read_text(encoding='utf-8',errors='replace')
    if code!=0: fail(f'Lean exit {code}: {module}; see build/logs/{module}.log')
    if 'declaration uses' in text and 'sorry' in text: fail('Unexpected sorry warning: '+module)
    for report in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text):
        if {s.strip() for s in report.split(',') if s.strip()}-AXIOMS: fail('Unexpected axiom: '+module)
    record={'module':module,'source_sha256':sha(src),'olean_sha256':sha(dst),'log_sha256':sha(log),'elapsed_s':round(time.monotonic()-start,3),'status':'passed'}
    print(json.dumps(record),flush=True)
    return record

def build(args,names):
    binary,env,identity=environment(args.dependency_root.resolve())
    BUILD.mkdir(exist_ok=True)
    statefile=BUILD/'progress.json'
    state=read(statefile) if statefile.exists() else {'identity':identity,'passed':{}}
    if state['identity']!=identity: fail('Build identity changed. Use a fresh extracted package; do not reuse these outputs.')
    seq=[('PEqualNP.Defs.'+m,ROOT/f'lean/PEqualNP/Defs/{m}.lean',ROOT/'lean') for m in ['ProofComplexity','SearchRUP']]
    seq += [(m,ROOT/f'research/rup-minimum/{m}.lean',ROOT/'research/rup-minimum') for m in names]
    t0=time.monotonic(); rebuild_tail=False
    for module,src,root in seq[:args.stop]:
        old=state['passed'].get(module); dst=OUT/(module.replace('.','/')+'.olean'); log=LOGS/(module+'.log')
        if not rebuild_tail and old and dst.exists() and log.exists() and old['source_sha256']==sha(src) and old['olean_sha256']==sha(dst) and old['log_sha256']==sha(log): continue
        if not rebuild_tail:
            # Invalidate downstream records before a possibly interrupted rebuild.
            start_index=next(i for i,t in enumerate(seq) if t[0]==module)
            for later,_,_ in seq[start_index:]: state['passed'].pop(later,None)
            statefile.write_text(json.dumps(state,indent=2)+'\n')
        rebuild_tail=True
        remaining=args.budget-(time.monotonic()-t0)
        if remaining<=1: print('Budget exhausted; rerun the same command to resume.'); return 2
        record=compile_one(binary,env,module,src,root,min(args.timeout,remaining),args.threads)
        state['passed'][module]=record
        statefile.write_text(json.dumps(state,indent=2)+'\n')
    print(f'PASS: requested prefix of {min(args.stop,245)} modules; full proof requires 245 and the check phase.')
    return 0

def check(args):
    binary,env,identity=environment(args.dependency_root.resolve())
    state=read(BUILD/'progress.json')
    if state['identity']!=identity or len(state['passed'])!=245: fail('Complete this build before checking the final theorem')
    for m,r in state['passed'].items():
        if sha(OUT/(m.replace('.','/')+'.olean'))!=r['olean_sha256'] or sha(LOGS/(m+'.log'))!=r['log_sha256']: fail('Changed build output: '+m)
    checks=BUILD/'statement'; checks.mkdir(exist_ok=True)
    stmt='''import PEqualNP.Defs.SearchRUP
open PEqualNP.ProofComplexity PEqualNP.Search
def ReleaseExpected : Prop :=
  ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
    IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7
'''
    use='''import ReleaseStatement
import CertifiedEight
theorem ReleaseStatementConfirmed : ReleaseExpected :=
  RUPResearch.CertifiedBounds.php54_ge8
#check RUPResearch.CertifiedBounds.php54_length_ge8
#print axioms ReleaseStatementConfirmed
#print axioms RUPResearch.CertifiedBounds.php54_ge8
#print axioms RUPResearch.CertifiedBounds.php54_length_ge8
'''
    for module,text in [('ReleaseStatement',stmt),('ReleaseCheck',use)]:
        src=checks/(module+'.lean'); src.write_text(text,encoding='utf-8')
        compile_one(binary,env,module,src,checks,args.timeout,args.threads)
    final=(LOGS/'ReleaseCheck.log').read_text(encoding='utf-8')
    reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',final)
    if len(reports)!=3 or any({x.strip() for x in r.split(',')}!=AXIOMS for r in reports): fail('Final axiom audit differs from expected three reports')
    print(final)
    print('PASS: separately elaborated statement and final axioms. This is not PequalNP submission or a leanchecker replay.')
    return 0

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('phase',choices=['verify','build','check'])
    ap.add_argument('--dependency-root',type=Path,default=ROOT/'lean/.lake/packages',help='default: this release dependency cache; explicit external cache is read-only')
    ap.add_argument('--timeout',type=float,default=300)
    ap.add_argument('--budget',type=float,default=600,help='hard compile-loop wall budget per invocation; setup checks add overhead')
    ap.add_argument('--threads',type=int,default=2)
    ap.add_argument('--stop',type=int,default=245,help='compile first N modules; 2 is a definition-only smoke check')
    a=ap.parse_args()
    if a.timeout<=0 or a.budget<=0 or not 1<=a.threads<=2 or not 1<=a.stop<=245: ap.error('positive budgets, 1–2 threads and 1–245 modules required')
    names=verify()
    if a.phase=='verify': return 0
    return build(a,names) if a.phase=='build' else check(a)

if __name__=='__main__':
    try: sys.exit(main())
    except (RuntimeError,subprocess.SubprocessError,OSError,ValueError) as exc:
        print('FAILED:',exc,file=sys.stderr); sys.exit(1)
