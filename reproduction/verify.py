#!/usr/bin/env python3
"""Exact-rational EDAB validation. Only Python standard library."""
from fractions import Fraction as Q
from itertools import product
from math import lcm, floor, ceil
from dataclasses import dataclass, replace
import random, json, csv, pathlib

if not __debug__:
    raise RuntimeError("Run these verification scripts without -O so assertions are active.")

@dataclass(frozen=True)
class Model:
    A: tuple; b: tuple; W: tuple; rho: tuple; eta: tuple
    X: tuple; U: tuple; gamma: tuple; r: tuple; alpha: tuple; delta: tuple
    @property
    def n(self): return len(self.A)
    @property
    def M(self):
        z=tuple(x/a for x,a in zip(self.X,self.alpha))
        assert all(v.denominator==1 and v>0 for v in z)
        return tuple(int(v) for v in z)
    @property
    def d(self): return tuple(floor(2*r/a) for r,a in zip(self.r,self.alpha))

def model(A, b, W, rho, eta, X, U, gamma, r, alpha, delta):
    return Model(tuple(tuple(Q(x) for x in row) for row in A),*(tuple(map(Q,t)) for t in (b,W,rho,eta,X,U,gamma,r,alpha,delta)))

def cells(m):
    # Three disjoint integer sign regions for each pair (l_j,l_j+d_j).
    ranges=[]
    for M,d in zip(m.M,m.d):
        ranges.append([(p,q,s,t) for p,q,s,t in
                       [(-M,min(M-d,-d-1),-1,-1),(max(-M,-d),min(M-d,-1),-1,1),
                        (max(-M,0),M-d,1,1)] if p<=q])
    yield from product(*ranges)

def coeffs(m,cell):
    d=m.d
    # An affine endpoint is represented by (intercept, slopes) in physical action units.
    # Own-state lower/upper extremizers are selected analytically (not by enumeration).
    out=[]
    for i in range(m.n):
        A,b,rho=m.A[i][i],m.b[i],m.rho[i]
        p,q,s,t=cell[i]
        if A>=rho: low=(1,0,s); high=(1,d[i],t)
        elif A<=-rho: low=(1,d[i],t); high=(1,0,s)
        else:
            if t==-1: low=high=(1,d[i],-1)
            elif s==1: low=high=(1,0,1)
            else: low=high=(0,0,1)
        pair=[]
        for lower,(v,offset,sign) in [(True,low),(False,high)]:
            k=-A+(-rho if lower else rho)*sign
            intercept=k*m.alpha[i]*offset + (-m.eta[i]+m.W[i] if lower else m.eta[i]-m.W[i])
            slopes=[]
            for j in range(m.n):
                if i==j: slopes.append(k*m.alpha[j]*v/b)
                else:
                    a=m.A[i][j]
                    intercept -= (min if lower else max)(Q(0),a*m.alpha[j]*d[j])
                    slopes.append(-a*m.alpha[j]/b)
            pair.append((intercept/b,tuple(slopes)))
        out.append(tuple(pair))
    return out

def direct_rows(m,l,h):
    # Independent oracle: maximize/minimize at endpoints and zero, no sign classification.
    L=[a*x for a,x in zip(m.alpha,l)]; H=[a*x for a,x in zip(m.alpha,h)]
    result=[]
    for i in range(m.n):
        vals=[L[i],H[i]]+([Q(0)] if L[i]<=0<=H[i] else [])
        low=max(-m.A[i][i]*x-m.rho[i]*abs(x) for x in vals)
        high=min(-m.A[i][i]*x+m.rho[i]*abs(x) for x in vals)
        off=[(m.A[i][j]*L[j],m.A[i][j]*H[j]) for j in range(m.n) if j!=i]
        result.append(((low-sum(min(a) for a in off)-m.eta[i]+m.W[i])/m.b[i],
                       (high-sum(max(a) for a in off)+m.eta[i]-m.W[i])/m.b[i]))
    return result

def demand(m,rows,delta):
    cost=Q(0); bounds=[]; action=[]
    for i,(lo,hi) in enumerate(rows):
        if delta is None:
            a=max(-m.U[i],lo); c=min(m.U[i],hi); step=Q(1)
        else:
            step=delta[i]; C=floor(m.U[i]/step)
            a=max(-C,ceil(lo/step)); c=min(C,floor(hi/step))
        bounds.append((a,c))
        if a>c: return None,bounds,action
        k=max(a,min(0,c)); u=k*step
        action.append(u); cost+=m.gamma[i]*abs(u)
    return cost,bounds,action

def compiled(m,delta):
    result=[]
    for cell in cells(m):
        coef=coeffs(m,cell)
        if delta is None:
            T=[1]*m.n
        else:
            T=[lcm(*( (pair[side][1][j]/delta[i]).denominator
                       for i,pair in enumerate(coef) for side in (0,1))) for j in range(m.n)]
        E=[]
        for (p,q,_,_),t in zip(cell,T):
            E.append((*range(p,min(q+1,p+t)),*range(max(p+t,q-t+1),q+1)))
        result.append((cell,coef,E))
    return result

def certificate(m,delta,check=False):
    comps=compiled(m,delta)
    N=sum(__import__('math').prod(map(len,E)) for _,_,E in comps)
    best=None; bestw=None; visited=0
    for cell,coef,E in comps:
        if delta is None:
            evaluate=lambda l: demand(m,[tuple(c+sum(a*x for a,x in zip(s,l)) for c,s in pair) for pair in coef],None)
        # use integer arithmetic on tick bounds for digital branch
        else:
            compiled_rows=[]
            for i,pair in enumerate(coef):
                row=[]
                for c,s in pair:
                    terms=[c/delta[i]]+[x/delta[i] for x in s]
                    D=lcm(*(x.denominator for x in terms))
                    row.append((D,tuple(int(x*D) for x in terms)))
                compiled_rows.append(row)
            C=[floor(u/d) for u,d in zip(m.U,delta)]
            weights=[g*d for g,d in zip(m.gamma,delta)]
            Dcost=lcm(*(x.denominator for x in weights))
            w=[int(x*Dcost) for x in weights]
            def evaluate(l):
                bounds=[]; action=[]; cost=0
                for i,((dl,al),(dh,ah)) in enumerate(compiled_rows):
                    nl=al[0]+sum(a*x for a,x in zip(al[1:],l))
                    nh=ah[0]+sum(a*x for a,x in zip(ah[1:],l))
                    a=max(-C[i],-((-nl)//dl)); c=min(C[i],nh//dh)
                    bounds.append((a,c))
                    if a>c: return None,bounds,action
                    k=max(a,min(0,c)); action.append(k*delta[i]); cost+=w[i]*abs(k)
                return Q(cost,Dcost),bounds,action
        for l in product(*E):
            visited+=1; h=tuple(x+d for x,d in zip(l,m.d))
            val,bounds,action=evaluate(l)
            if check:
                assert (val,bounds,action)==demand(m,direct_rows(m,l,h),delta)
            if val is None: return dict(value=None,N=N,visited=visited,l=l,h=h,bounds=bounds,empty_row=len(bounds),action=None)
            if best is None or val>best: best=val;bestw=(l,h,bounds,action)
    l,h,bounds,action=bestw
    assert (best,bounds,action)==demand(m,direct_rows(m,l,h),delta)
    return dict(value=best,N=N,visited=visited,l=l,h=h,bounds=bounds,action=action)

def boxes(m,all_widths=False):
    if all_widths:
        for lh in product(*[[(l,h) for l in range(-M,M+1) for h in range(l,min(M,l+d)+1)] for M,d in zip(m.M,m.d)]):
            yield tuple(z[0] for z in lh),tuple(z[1] for z in lh)
    else:
        for l in product(*(range(-M,M-d+1) for M,d in zip(m.M,m.d))):
            yield l,tuple(x+d for x,d in zip(l,m.d))

def brute(m,delta,all_widths=False):
    result=Q(0)
    failed=False
    for l,h in boxes(m,all_widths):
        v,*_=demand(m,direct_rows(m,l,h),delta)
        if v is None:failed=True
        else:result=max(result,v)
    return None if failed else result

def command_oracle(m,l,h,delta):
    # Independent brute enumeration of every tick vector and state corner/sign kink.
    L=[a*x for a,x in zip(m.alpha,l)];H=[a*x for a,x in zip(m.alpha,h)]
    grid=[(a,b,Q(0)) if a<0<b else (a,b) for a,b in zip(L,H)]
    X=list(product(*grid))
    best=None
    for k in product(*(range(-floor(u/d),floor(u/d)+1) for u,d in zip(m.U,delta))):
        u=[x*d for x,d in zip(k,delta)]
        if all(abs(sum(a*z for a,z in zip(m.A[i],x))+m.b[i]*u[i])+m.W[i] <= m.rho[i]*abs(x[i])+m.eta[i] for x in X for i in range(m.n)):
            v=sum(g*abs(x) for g,x in zip(m.gamma,u))
            best=v if best is None else min(best,v)
    return best

def cutoff(m,P):
    D=[u.denominator for u in m.U]
    for cell in cells(m):
        for i,pair in enumerate(coeffs(m,cell)):
            D[i]=lcm(D[i],*(v.denominator for c,s in pair for v in (c,*s)))
    Dcost=lcm(P.denominator,*(d*g.denominator for d,g in zip(D,m.gamma)))
    K=0
    while 2**K < max(*D,Dcost*sum(m.gamma)): K+=1
    return K,D,Dcost

def dyadic(k,n): return (Q(1,2**k),)*n

def eventual_oracle(m,P):
    """Characterization by all boxes (small cases; checks exact equalities)."""
    def dy(x): return x.denominator & (x.denominator-1)==0
    for l,h in boxes(m):
        rows=direct_rows(m,l,h);v,bounds,acts=demand(m,rows,None)
        if v is None or v>P:return False
        if any(a==c and not dy(a) for a,c in bounds):return False
        if v==P and any(not dy(a) for a in acts):return False
    return True

def admits(m,P,k):
    v=certificate(m,dyadic(k,m.n))['value']
    return v is not None and v<=P

def fixtures():
    B=model([[1,1],[-1,1]],[1]*2,[0]*2,['4/5']*2,['7/100','11/100'],[1]*2,['6/5']*2,[1]*2,['1/10','1/20'],['1/16']*2,['1/16']*2)
    M=replace(B,eta=(Q(2,25),Q(3,25)))
    T=model([[1,'-1/4','1/4'],['1/4',1,'-1/4'],['-1/4','1/4',1]],[1]*3,['1/64']*3,['1/2']*3,['1/4']*3,[1]*3,[2]*3,[1,'3/2','1/2'],['1/16']*3,['1/16']*3,['1/16']*3)
    # Negative self-dynamics and a weak self-dynamic channel (|Aii|<rho_i).
    G=model([['-3/4','1/4'],['1/4','1/8']],[1,1],[0,0],['1/2','1/2'],['1/4','1/4'],[1,1],[1,1],[1,'3/2'],['1/16','1/16'],['1/16','1/16'],['1/16','1/16'])
    # Scalar exact budget bottleneck: real minimum 1/3 at x=±1, all row widths positive.
    J=model([['2/3']],[1],[0],[0],['1/3'],[1],[1],[1],[0],[1],[1])
    # Singleton non-dyadic even under abundant resource.
    S=model([['1/3']],[1],[0],[0],[0],[1],[1],[1],[0],[1],[1])
    return B,M,T,G,J,S

def random_model(rng,n,regime):
    A=[[Q(rng.randint(-3,3),2) for j in range(n)] for i in range(n)]
    rho=tuple(rng.choice([Q(0),Q(1,4),Q(1,2)]) for i in range(n))
    if regime=='original':
        for i in range(n):A[i][i]=rho[i]+Q(rng.randrange(3),2)
    X=(Q(1),)*n
    eta=tuple((1-r)*rng.choice([Q(1,2),Q(1)]) for r in rho)
    return Model(tuple(map(tuple,A)),tuple(rng.choice([Q(1),Q(3,2),Q(2)]) for _ in range(n)),tuple(rng.choice([Q(0),Q(1,8)]) for i in range(n)),rho,eta,X,tuple(rng.choice([Q(1,2),Q(1),Q(2)]) for _ in range(n)),tuple(rng.choice([Q(1),Q(3,2)]) for _ in range(n)),tuple(rng.choice([Q(0),Q(1,4),Q(1,2)]) for _ in range(n)),tuple(rng.choice([Q(1),Q(1,2)]) for _ in range(n)),tuple(rng.choice([Q(1),Q(1,2),Q(1,4)]) for _ in range(n)))

def stringify(obj):
    if isinstance(obj,Q):return str(obj)
    raise TypeError(type(obj))
def main():
    directory=pathlib.Path(__file__).parent
    b,m,t,g,j,s=fixtures()
    records=[]
    for name,F,P in [('baseline',b,Q(123,100)),('positive_margin',m,Q(5,4)),('disturbed_3d',t,Q(4)),('general_diagonal',g,Q(2))]:
        for k in [2,4,8,12,16,20,24]:
            M=replace(F,alpha=dyadic(k,F.n),delta=dyadic(k,F.n))
            R=certificate(M,None,True)
            D=certificate(M,M.delta,True)
            count=__import__('math').prod(2*x-d+1 for x,d in zip(M.M,M.d))
            records.append(dict(model=name,bits=k,boxes=count,candidates=D['N'],visited=D['visited'],real=R['value'],digital=D['value'],pass_budget=D['value'] is not None and D['value']<=P,witness=D))
    with open(directory/'sweep.json','w') as f:json.dump(records,f,default=stringify,indent=2)
    with open(directory/'sweep.csv','w') as f:
        keys=['model','bits','boxes','candidates','visited','real','digital','pass_budget'];w=csv.DictWriter(f,keys,lineterminator="\n",extrasaction='ignore');w.writeheader();w.writerows(records)
    rng=random.Random(20261231)
    summary={}
    cases_by_model=[]
    for regime,count in [('original',120),('general',360)]:
        finite=invalid=allwidth=cmd=0
        for z in range(count):
            n=1+z%3;F=random_model(rng,n,regime)
            D=certificate(F,F.delta,True)['value']; B=brute(F,F.delta)
            assert D==B
            assert D==brute(F,F.delta,True)
            allwidth+=1
            if n<=2 and z%4==0:
                for l,h in boxes(F):
                    assert command_oracle(F,l,h,F.delta)==demand(F,direct_rows(F,l,h),F.delta)[0];cmd+=1
            finite+=D is not None;invalid+=D is None
            cases_by_model.append(dict(regime=regime, index=z, n=n, budget=D,
                all_boxes=__import__('math').prod((d+1)*(2*M+1)-d*(d+1)//2 for M,d in zip(F.M,F.d)),
                maximal_boxes=__import__('math').prod(2*M-d+1 for M,d in zip(F.M,F.d))))
        summary[regime]=dict(models=count,finite=finite,infeasible=invalid,all_width_models=allwidth,direct_command_boxes=cmd)
    with (directory/'all_widths.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f, lineterminator="\n", fieldnames=cases_by_model[0])
        writer.writeheader()
        writer.writerows(cases_by_model)
    # Cutoff validated against separate equality-based oracle and finer grids.
    # Guard high denominator complexity by using the small models' own boxes on this test.
    checks=[];rng=random.Random(80617)
    cases=[('budget_tight',j,Q(1,3)),('budget_slack',j,Q(1,2)),('odd_singleton',s,Q(1)),
           ('positive_margin',m,Q(5,4)),('general_diagonal',g,Q(2))]
    for z in range(120):
        F=random_model(rng,1+z%2,'general')
        R=brute(F,None)
        p= rng.choice([Q(0),Q(1,2),Q(2)]) if R is None else rng.choice([R,R+Q(1,8),max(Q(0),R-Q(1,8))])
        cases.append((f'random_{z}',F,p))
    for name,F,P in cases:
        K,D,H=cutoff(F,P); expected=eventual_oracle(F,P)
        # Independent exhaustive enumeration at K and K+2 for the small fixed families.
        vals=[brute(F,dyadic(k,F.n)) for k in [K,K+1,K+2]]
        passes=[x is not None and x<=P for x in vals]
        assert passes==[expected]*3
        assert admits(F,P,K)==expected
        checks.append(dict(case=name,P=P,K=K,D=D,Dcost=H,passes=passes,values=vals))
    summary['cutoff']=dict(cases=len(checks),feasible=sum(z['passes'][0] for z in checks),infeasible=sum(not z['passes'][0] for z in checks),checks=checks)
    feasible=[]; bounded=[]
    for k in product(range(7),repeat=2):
        steps=tuple(Q(1,2**x) for x in k);v=certificate(m,steps,True)['value']
        assert v==brute(m,steps)
        bounded.append(dict(bits=k,threshold=v,feasible=v is not None and v<=Q(5,4)))
        if v is not None and v<=Q(5,4):feasible.append((sum(k),k,v))
    summary['allocation']=dict(optimum=min(feasible),feasible_profiles=len(feasible),total_profiles=49,profiles=bounded)
    with open(directory/'validation.json','w') as f:json.dump(summary,f,default=stringify,indent=2)
    print(json.dumps({k:v if k not in ('cutoff','allocation') else {a:b for a,b in v.items() if a not in ('checks','profiles')} for k,v in summary.items()},default=stringify,indent=2))
if __name__=='__main__':main()
