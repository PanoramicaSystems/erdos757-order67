"""Compile and replay the direct statements of the supplementary questions.
Run after extra.py with the same compiler, cache and application objects."""
import argparse,os,re,runpy,time
from pathlib import Path

root = Path(__file__).resolve().parents[1]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',type=Path,default=root/'Lean')
p.add_argument('--packages',type=Path)
p.add_argument('--apps',type=Path,default=root/'.application-build')
p.add_argument('--out',type=Path,default=root/'.literal-build')
p.add_argument('--mode',choices=['all','build','replay'],default='all')
args=p.parse_args()
start=time.monotonic()
repo,apps,out = (f.resolve() for f in (args.lean,args.apps,args.out))
cache=(args.packages or repo/'.lake/packages').resolve()
s=runpy.run_path(str(repo/'check.py'))
s['check_environment'](cache)
s['check_sources']()
require,log,utc,call=(s[n] for n in ['require','log','utc','call'])
names=['Questions','SurvivingPaths','PositiveDistances','GraphClient','ArithmeticClient']
axioms={'SurvivingPaths':['path_minimum'],'PositiveDistances':['admissible_iff','largest_iff'],
        'GraphClient':['graph_question','same_deletion'],
        'ArithmeticClient':['arithmetic_question','arithmetic_ceiling','thirty_two','forces_paths']}
os.environ['LEAN_PATH']=os.pathsep.join([str(out),str(apps),os.environ['LEAN_PATH']])
log(utc(),args.mode,'direct statements')
if args.mode!='replay':
    require(not any(out.rglob('*.olean')),'use a fresh --out directory')
    out.mkdir(parents=True,exist_ok=True)
os.chdir(root/'literal')
require(set(f.stem for f in Path('.').glob('*.lean'))==set(names),'source inventory')
known={'OPL.Liu757.Imports'}
for dep in ('Progressions','Connectivity','Equivalence','Sharpness'):
    require((apps/(dep+'.olean')).is_file(),'build applications first: '+dep)
    known.add(dep)
for name in names:
    file=Path(name+'.lean')
    dest=out/(name+'.olean')
    require(not s['obj'](name).exists() and not (apps/(name+'.olean')).exists(),'module name collision')
    data=file.read_text()
    require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',data),name)
    imports=set(re.findall(r'^(?:public )?(?:meta )?import ([\w.]+)',data,re.M))
    require(imports<=known,'imports '+str(imports-known))
    if args.mode!='replay':
        log(utc(),'Checking','literal/'+name)
        result=call(['lean','-DwarningAsError=true','-o',dest,file])
        s['axioms'](result,['Questions757.'+tag for tag in axioms.get(name,[])])
    require(dest.is_file(),'missing '+str(dest))
    known.add(name)
if args.mode!='build':
    os.chdir(repo)
    s['replay'](names)
log(utc(),'PASS',len(names),'literal modules,',args.mode,'elapsed seconds',round(time.monotonic()-start,2))
