"""Smallest common precision at several fixed baseline information resolutions."""
from pathlib import Path
import sys
import json
from fractions import Fraction as Q
from dataclasses import replace
import verify as v
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import edab

def run():
    base = v.fixtures()[0]
    c = edab.Model.read(edab.load(HERE.parent/'examples/original.json'))
    rows=[]
    for s in [4,8,16]:
        a=Q(1,2**s)
        m=replace(base,alpha=(a,a))
        diag=edab.dyadic_existence(c,a,'123/100')
        assert diag['feasible']
        attempts=[]
        for k in range(s,diag['K']+1):
            delta=Q(1,2**k)
            r=edab.certify(c,a,delta,declared_budget='123/100')
            assert edab.verify_certificate(c,a,delta,r)
            val=v.certificate(m,(delta,delta),check=True)['value']
            assert r['required_budget']==(str(val) if val is not None else None)
            attempts.append({k:r})
            if r.get('admitted'):
                break
        assert len(attempts)>=2 and r['admitted']
        prior=attempts[-2][k-1]
        assert prior['status']=='infeasible' or prior.get('admitted') is False
        rows.append(dict(state_bits=s,first_common_bits=k,threshold=r['required_budget'],
                         diagnosis=diag,attempts=attempts))
        print(s,k,r['required_budget'],diag['K'])
    (HERE/'refinement.json').write_text(json.dumps(rows,indent=2)+'\n')

if __name__=='__main__':
    run()
