"""Compile and replay the independent applications after Lean/check.py.
No application is imported by the main proof or its literal client."""
import argparse
import os
from pathlib import Path
import re
import runpy
import time

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean',type=Path,default=root/'Lean')
parser.add_argument('--packages',type=Path,help='same read-only cache option as check.py')
parser.add_argument('--out',type=Path,default=root/'.application-build')
parser.add_argument('--mode',choices=['all','build','replay'],default='all')
parser.add_argument('--through',choices=['audit','corollary','endpoint','sharp'],default='sharp')
args = parser.parse_args()
start = time.monotonic()
repo = args.lean.resolve()
out = args.out.resolve()
cache = (args.packages or (repo/'.lake/packages')).resolve()
support = runpy.run_path(str(repo/'check.py'))
log, utc, call, require = (support[x] for x in ('log','utc','call','require'))
support['check_environment'](cache)
support['check_sources']()
require(support['obj']('ExactClient').is_file(),'build the main proof first')
os.environ['LEAN_PATH'] = str(out)+os.pathsep+os.environ['LEAN_PATH']

orders = {
    'audit': 'Wording Equivalence BareClient',
    'corollary': 'ShadowProof Shadow Progressions Eight Relabel Application Numerical S1Data HitTest S1Arithmetic S1Proof',
    'endpoint': 'OrderFree SmallPairs Ten RimAtFourteen BaseCross RowChoice EndpointMap Classification OnlyRim UniqueSplit Connectivity',
    'sharp': 'Capacity FiniteCaps Distances Congruence Localize LayerGeometry Preserve Sharpness'}
claims = {
    'Equivalence': ['Wording757.translate'],
    'BareClient': ['Wording757.no_example'],
    'Shadow': ['Descent.shadow_connectivity_four','Descent.shadow_cut_bound'],
    'Application': ['Progression757.ap_inQ','Progression757.complement','Progression757.cut_sidon'],
    'S1Arithmetic': ['Review757.S1.membership'],
    'S1Proof': ['Review757.S1.at_fourteen','Review757.S1.arithmetic_endpoint'],
    'Classification': ['Review757.classify'],
    'UniqueSplit': ['Review757.unique_split'],
    'Connectivity': ['Review757.connectivity','Review757.unique_cut'],
    'Sharpness': ['Progression757.sharp_examples','Progression757.exact_restricted']}
log(utc(),args.mode,'through',args.through)
if args.mode != 'replay':
    require(not any(out.rglob('*.olean')),'Use a fresh --out directory')
    out.mkdir(parents=True,exist_ok=True)
modules = []
known = set(n.replace('/','.') for n in support['all_names'])
for group, order in orders.items():
    folder = root/group
    os.chdir(folder)
    require(set(p.stem for p in folder.glob('*.lean')) == set(order.split()), 'source inventory '+group)
    for name in order.split():
        require(name not in known, 'duplicate '+name)
        source = Path(name+'.lean')
        dest = out/(name+'.olean')
        data = source.read_text()
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',data),name)
        imports = set(re.findall(r'^(?:public )?(?:meta )?import ([\w.]+)',data,re.M))
        require(imports <= known, 'imports '+str(imports-known))
        if args.mode != 'replay':
            log(utc(), 'Checking',group+'/'+name)
            output = call(['lean','-DwarningAsError=true','-o',dest,source])
            support['axioms'](output,claims.get(name,[]))
        require(dest.is_file(), 'missing '+str(dest))
        modules.append(name)
        known.add(name)
    if args.through == group:
        break
if args.mode != 'build':
    os.chdir(repo)
    support['replay'](modules)
log(utc(),'PASS',len(modules),'application modules,',args.mode,'elapsed seconds',round(time.monotonic()-start,2))
