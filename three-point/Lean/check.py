"""Private build and verification. Python 3.10+, pinned Lean on PATH."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import re
import shlex
import subprocess as sp
import time

root = Path(__file__).resolve().parent
os.chdir(root)
out = root / '.lake/build/lib/lean'
def log(*args):
    print(*args, flush=True)
def utc():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')
def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)
def execute(cmd):
    return sp.run([str(x) for x in cmd], stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
def show(r, expect=True):
    log('+', shlex.join(r.args))
    if r.stdout:
        log(r.stdout.rstrip())
    log('exit', r.returncode)
    require((r.returncode == 0) == expect, 'unexpected command status')
    return r.stdout
def call(cmd, expect=True):
    return show(execute(cmd), expect)
def lst(name):
    return Path(name+'.txt').read_text().splitlines()
up, original, kit, forward = map(lst, ['upstream-modules','modules','added','forward'])
all_names = up + original + kit + forward
def src(m):
    return Path(m+'.lean')
def obj(m):
    return out / (m+'.olean')
def check_environment(packages):
    version = call(['lean','--version'])
    require('4.37.0-rc2' in version and '97c12b4b3a30da846df0acb6ea9bedffa21428ea' in version,
            'wrong compiler')
    paths = [str(out)]
    for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
        path = packages / p['name']
        rev = sp.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
        log('revision', p['name'], rev)
        require(rev == p['rev'], 'wrong revision '+str(path))
        paths.append(str(path/'.lake/build/lib/lean'))
    os.environ.update(LEAN_PATH=os.pathsep.join(paths),LEAN_NUM_THREADS='1')
def check_sources():
    require(list(map(len,[up,original,kit,forward])) == [393,23,15,33], 'module counts')
    require(len(set(all_names)) == len(all_names),'duplicate source')
    require(set(Path('.').glob('*.lean')) == {src(m) for m in original+kit+forward},'unexpected root source')
    require(set(Path('OPL').rglob('*.lean')) == {src(m) for m in up},'OPL inventory')
    require(Path('ExactClient.lean').read_text().replace('import Completion','import tests.WeakProducer')
            .replace('Descent.complete_exclusion','WitnessControl.above23') ==
            Path('tests/WeakFail.lean').read_text(),'changed control')
    found = set()
    deps = {}
    for m in all_names:
        data = src(m).read_text()
        ds = re.findall(r'^(?:public )?(?:meta )?import ([\w.]+)',data,re.M)
        deps[m] = {x.replace('.','/') for x in ds if not x.startswith('Mathlib.')}
        require(deps[m] <= found, (m, deps[m]-found))
        found.add(m)
        if m in kit+forward:
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',data), m)
    for row in Path('source.sha256').read_text().splitlines():
        digest, name = row.split('  ',1)
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest,'digest '+name)
    log('Source inventory, checksums, new source scan and dependency order OK.')
    return deps
def compile_one(m):
    dest = obj(m)
    dest.parent.mkdir(exist_ok=True,parents=True)
    flags = [] if m in up else ['-DwarningAsError=true']
    return execute(['lean',*flags,'-o',dest.relative_to(root),src(m)])
def build(names, deps, jobs):
    finished = set(all_names)-set(names)
    active, pending = {}, list(names)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            for m in pending.copy():
                if len(active) == jobs:
                    break
                if deps[m] <= finished:
                    log(utc(),'Checking',m)
                    pending.remove(m)
                    active[pool.submit(compile_one,m)] = m
            require(active,'dependency cycle')
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                m = active.pop(f)
                show(f.result())
                require(obj(m).is_file(),'object missing '+m)
                finished.add(m)
def axioms(text, names):
    for name in names:
        m = re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]+)\]',text)
        require(m and set(m[1].split(', ')) == {'propext','Classical.choice','Quot.sound'},
                'unexpected axiom report for '+name)
        log('axioms OK',name)
def audit():
    targets = {
      'Verified':['Liu757.transversal_bound','Liu757.propositionFour','Descent.exclusion_if_reduced'],
      'LowSlack':['Descent.forced_three','Descent.pair_e','Descent.overlap_strict',
                  'Descent.nonadjacent_split','Descent.fixed_cut_bound'],
      'Consumer':['Consumer.two','Consumer.pair','Consumer.plus_four'],
      'ReductionProof':['Descent.Forward.reduction'],
      'Completion':['Descent.earlier_reduction','Descent.complete_exclusion'],
      'ExactClient':['PrivateReview757.exact_claim']}
    for m,names in targets.items():
        axioms(call(['lean','-DwarningAsError=true',src(m)]),names)
    log('CONDITIONAL positive control')
    call(['lean','-DwarningAsError=true','tests/OldOK.lean'])
    show(compile_one('tests/WeakProducer'))
    for test,marker in [('OldFail','EarlierReduction'),('WeakFail','23 <')]:
        log('EXPECTED NEGATIVE CONTROL',test)
        text = call(['lean',src('tests/'+test)], False)
        require('type mismatch' in text.lower() and marker in text and '14 <' in text,
                'control failed for wrong reason')
    log('Both negative controls were rejected as expected.')
def replay(names):
    log(utc(),'Kernel replay',len(names),'modules')
    cmd = ['leanchecker','-v']
    if set(up)<=set(names):
        cmd.append('OPL')
    cmd += [n.replace('/','.') for n in names if n not in up]
    result = call(cmd)
    got = set(re.findall('^replaying (\\S+)',result,re.M))
    missing = {m.replace('/','.') for m in names} - got
    require(not missing,'not replayed: '+str(missing))
    log(utc(),'All requested modules replayed.',len(got))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages',type=Path,default=Path('.lake/packages'),
                        help='optional read-only Lake packages directory with the exact cached pins')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--mode',choices=['clean','additions','audit','replay','quick-replay'],default='clean')
    args=parser.parse_args()
    start=time.monotonic()
    log(utc(),'mode',args.mode)
    check_environment(args.packages.resolve())
    deps=check_sources()
    if args.mode=='clean':
        require(not any(out.rglob('*.olean')), 'Use a fresh extraction for a clean build')
        build(all_names,deps,args.jobs)
    if args.mode=='additions':
        require(all(obj(m).is_file() for m in up+original),'run the original verify.py first')
        build(kit+forward,deps,args.jobs)
    if args.mode in ['audit','clean','additions']:
        audit()
    if args.mode in ['clean','replay']:
        replay(all_names)
    if args.mode in ['additions','quick-replay']:
        replay(original+kit+forward)
    log(utc(),'PASS',args.mode,'elapsed seconds',round(time.monotonic()-start,2))
if __name__=='__main__':
    main()
