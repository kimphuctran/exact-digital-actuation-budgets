"""Reproduce the unrestricted optimum certificate at unit bit costs."""
from verify import *
m=fixtures()[1];P=Q(5,4); outcomes=[]
for k in product(range(10),repeat=2):
    if sum(k)<=9:
        steps=tuple(Q(1,2**x) for x in k)
        val=certificate(m,steps,True)['value']
        assert val==brute(m,steps)
        if val is not None and val<=P: assert sum(k)>=9
        outcomes.append({'bits':k,'cost':sum(k),'value':val,'feasible':val is not None and val<=P})
assert any(x['feasible'] for x in outcomes)
json.dump(outcomes,open(pathlib.Path(__file__).parent/'unrestricted_precision.json','w'),default=stringify,indent=2)
print('Verified all',len(outcomes),'profiles of cost <= 9;',sum(x['feasible'] for x in outcomes),'feasible.')
