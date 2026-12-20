"""Check the name and axiom inventory in the lean4export 3 JSONL stream."""
from pathlib import Path
import json, hashlib, sys
from collections import Counter
p=Path(sys.argv[1])
names={0:''}
counts=Counter()
axioms=set()
targets=set(sys.argv[2:])
digest=hashlib.sha256()
with p.open('rb') as f:
    for line in f:
        digest.update(line)
        if line.startswith((b'{"ie":',b'{"il":')):
            continue
        d=json.loads(line)
        if 'in' in d:
            tag=d.get('str',d.get('num'))
            pre=names[tag['pre']]
            names[d['in']]=(pre+'.' if pre else '')+str(tag.get('str',tag.get('i')))
            continue
        if 'meta' in d:
            print('metadata',d['meta'])
            continue
        key=next(iter(d))
        counts[key]+=1
        if key in {'thm','axiom'}:
            n=names[d[key]['name']]
            if key=='axiom':
                axioms.add(n)
                print('axiom',n)
            if n in targets and key=='thm':
                print('theorem',n)
                targets.remove(n)
print('sha256',digest.hexdigest())
print('record counts',dict(counts))
if targets: raise SystemExit('Missing theorems: '+repr(targets))
if axioms!={'Quot.sound','propext','Classical.choice'}: raise SystemExit('Unexpected axiom set')
print('Inventory verified. Term validity checked separately by the kernel.')
