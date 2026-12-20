"""Type tests from separate temporary directories after a main build.
Reads only previously verified objects in Lean/.lake/build and the locked
packages. All control files are copied, without modification.
"""
import argparse
from pathlib import Path
import os,runpy,shutil,tempfile
base=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean',type=Path,default=base/'Lean')
parser.add_argument('--packages',type=Path)
args=parser.parse_args()
repo=args.lean.resolve()
packages=(args.packages or (repo/'.lake/packages')).resolve()
k=runpy.run_path(str(repo/'check.py'))
k['check_environment'](packages)
k['check_sources']()
call,log,require=k['call'],k['log'],k['require']
# Resolve a toolchain from Lean/ before switching into a scratch folder.
prefix=Path(k['execute'](['lean','--print-prefix']).stdout.strip())
require((prefix/'bin/lean').is_file(),'missing pinned compiler')
os.environ['PATH']=str(prefix/'bin')+os.pathsep+os.environ['PATH']
lean_path=os.environ['LEAN_PATH']
for tag,source,marker in [
        ('CONDITIONAL','tests/OldOK.lean',''),
        ('EXPECTED REJECTION OF ORIGINAL PREMISE','tests/OldFail.lean','EarlierReduction'),
        ('EXPECTED REJECTION OF WEAKER ORDER','tests/WeakFail.lean','23 <'),
        ('UNCONDITIONAL','ExactClient.lean','')]:
    log(k['utc'](),tag)
    with tempfile.TemporaryDirectory(prefix='client757-') as name:
        directory=Path(name)
        os.chdir(directory)
        os.environ['LEAN_PATH']=name+os.pathsep+lean_path
        (directory/'tests').mkdir()
        shutil.copyfile(repo/source,source)
        main=['lean','-DwarningAsError=true']
        if marker=='23 <':
            dep='tests/WeakProducer'
            shutil.copyfile(repo/(dep+'.lean'),dep+'.lean')
            call([*main,'-o',dep+'.olean',dep+'.lean'])
        if marker:
            output=call([*main,source],False)
            require('type mismatch' in output.lower() and '14 <' in output and marker in output,
                    'wrong negative-control diagnostic')
        else:
            output=call([*main,source])
            k['axioms'](output,['PrivateReview757.exact_claim'])
        os.chdir(repo)
log('PASS all four clients, including both expected rejections')
