"""Cross-check the library, sign-cell face test and independent rational oracles."""
import csv
import json
import random
import sys
from pathlib import Path
from fractions import Fraction as Q
from dataclasses import replace
import verify as v

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import edab


def core(m):
    return edab.Model.read(dict(A=m.A, b=m.b, X=m.X, W=m.W, rho=m.rho,
                                eta=m.eta, rbar=m.r, gamma=m.gamma, U=m.U))


def cross_check(m, budget):
    c = core(m)
    expected = v.eventual_oracle(m, budget)
    actual = edab.dyadic_existence(c, m.alpha, budget)
    k, d, dp = v.cutoff(m, budget)
    assert (k, d, dp) == (actual['K'], actual['D'], actual['D_P'])
    assert actual['feasible'] == expected
    assert v.admits(m, budget, k) == expected
    return dict(result=expected, K=k, checked=actual['checked'],
                reason=actual.get('reason', 'feasible'))


def run():
    rng = random.Random(20261231)
    records = list(csv.DictReader((HERE / 'all_widths.csv').open()))
    for r in records:
        m = v.random_model(rng, int(r['n']), r['regime'])
        c = core(m)
        answer = edab.certify(c, m.alpha, m.delta)
        assert answer['status'] in ('finite','infeasible')
        assert (answer['required_budget'] or '') == r['budget']
        assert answer['maximal_boxes'] == int(r['maximal_boxes'])
        assert edab.verify_certificate(c, m.alpha, m.delta, answer)
    assert len(records) == 480
    B,M,T,G,J,S = v.fixtures()
    data = json.loads((HERE / 'sweep.json').read_text())
    for r in data:
        m = {'baseline':B, 'positive_margin':M, 'disturbed_3d':T,
             'general_diagonal':G}[r['model']]
        step = Q(1, 2**r['bits'])
        c = core(m)
        ans = edab.certify(c,step,step)
        assert ans['required_budget'] == r['digital']
        assert ans['candidate_vertices'] == r['candidates']
        assert ans['checked_vertices'] == r['visited']
        assert edab.continuous_budget(c,step)['required_budget'] == r['real']
        assert edab.verify_certificate(c,step,step,ans)
    assert len(data) == 28
    rng = random.Random(80617)
    cases = [(J,Q(1,3)),(J,Q(1,2)),(S,Q(1)),(M,Q(5,4)),(G,Q(2))]
    for z in range(120):
        m = v.random_model(rng,1+z%2,'general')
        R = v.brute(m,None)
        p = rng.choice([Q(0),Q(1,2),Q(2)]) if R is None else rng.choice([R,R+Q(1,8),max(Q(0),R-Q(1,8))])
        cases.append((m,p))
    existing = [cross_check(*case) for case in cases]
    assert len(existing) == 125 and sum(r['result'] for r in existing) == 56
    # Longer axes exercise faces with interior integer points. Vary odd denominators.
    rng = random.Random(41769)
    extra = []
    for z in range(180):
        n = 1+z%2
        m = v.random_model(rng,n,'general')
        m = replace(m,alpha=tuple(Q(1,rng.choice([4,5,7,9])) for _ in range(n)),
                    b=tuple(rng.choice([Q(3,2),Q(5,3),Q(1)]) for _ in range(n)),
                    r=tuple(rng.choice([Q(0),Q(1,8),Q(1,4)]) for _ in range(n)))
        real = v.brute(m,None)
        p = Q(2) if real is None else real + rng.choice([Q(0),Q(0),Q(1,9)])
        extra.append(cross_check(m,p))
    example = v.model([['1/3']],[1],[0],[0],['5/6'],[4],[1],[1],['5/2'],[1],[1])
    axial = edab.dyadic_existence(core(example),1,1)
    assert not axial['feasible'] and axial['left']==[-3] and axial['lower']==['1/6']
    assert [v.demand(example,v.direct_rows(example,(l,),(l+5,)),None)[2][0]
            for l in range(-4,0)] == [Q(1,2),Q(1,6),Q(-1,6),Q(-1,2)]
    large = {}
    for name,m,p in [('baseline',B,Q(123,100)),('positive_margin',M,Q(5,4)),
                      ('disturbed_3d',T,Q(4)),('general_diagonal',G,Q(2))]:
        large[name] = edab.dyadic_existence(core(m),Q(1,2**16),p)
    summary = dict(contract_replays=len(records),sweep_replays=len(data),
                   fixed_cutoff_comparisons=len(existing),extra_comparisons=len(extra),
                   extra_feasible=sum(e['result'] for e in extra),
                   all_boxes=sum(int(r['all_boxes']) for r in records),
                   maximal_boxes=sum(int(r['maximal_boxes']) for r in records))
    out = dict(summary=summary,axial_example=axial,large=large,
               original_checks=existing,additional_checks=extra)
    (HERE/'cross_check.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
    print(json.dumps(large,indent=2))


if __name__ == '__main__':
    run()
