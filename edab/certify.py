"""Exact residue-vertex certificates for quantized componentwise decay.

Python standard library only. Exact rational point parameters; no physical I/O.
Budget None with status 'infeasible' means an empty quantized row; status
'inconclusive' means the explicit computation limit was reached.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
import json
from pathlib import Path
from typing import Sequence

def q(x):
    if isinstance(x,bool) or not isinstance(x,(int,str,Q)):raise ValueError("use exact rational strings/integers")
    return Q(x)

def load(path):
    def unique(pairs):
        d={}
        for k,v in pairs:
            if k in d:raise ValueError("duplicate key: "+k)
            d[k]=v
        return d
    return json.loads(Path(path).read_text(),parse_float=str,object_pairs_hook=unique,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))

def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)
def as_grid(values,n):
    if isinstance(values,(str,int,Q)):values=[values]*n
    result=tuple(map(q,values))
    if len(result)!=n or any(v<=0 for v in result):raise ValueError("invalid grid")
    return result

@dataclass(frozen=True)
class Model:
    A:tuple; b:tuple; X:tuple; W:tuple; rho:tuple; eta:tuple; rbar:tuple; gamma:tuple; U:tuple
    @property
    def n(self):return len(self.b)
    @classmethod
    def read(cls,raw):
        p=raw["plant"] if "plant" in raw else raw
        fields=("b","X","W","rho","eta","rbar","gamma","U")
        obj=cls(tuple(tuple(map(q,row)) for row in p["A"]),*(tuple(map(q,p[k])) for k in fields))
        n=obj.n
        if n<1 or len(obj.A)!=n or any(len(row)!=n for row in obj.A) or any(len(getattr(obj,k))!=n for k in fields):
            raise ValueError("dimension mismatch")
        for i in range(n):
            if not (obj.b[i]>0 and obj.X[i]>0 and obj.gamma[i]>0 and 0<=obj.rho[i]<1 and obj.A[i][i]>=obj.rho[i]
                    and 0<=obj.W[i] and 0<=obj.eta[i]<=(1-obj.rho[i])*obj.X[i] and 0<=obj.rbar[i]<=obj.X[i] and obj.U[i]>=0):
                raise ValueError("model admissibility premise fails")
        return obj

@dataclass(frozen=True)
class Grid:
    alpha:tuple; delta:tuple; M:tuple; d:tuple; cap:tuple
    @classmethod
    def create(cls,c,alpha,delta):
        a=as_grid(alpha,c.n);u=as_grid(delta,c.n)
        m=[x/s for x,s in zip(c.X,a)]
        if any(v.denominator!=1 for v in m):raise ValueError("state domain must be grid aligned")
        M=tuple(map(int,m))
        d=tuple(floor(2*r/s) for r,s in zip(c.rbar,a))
        cap=tuple(floor(v/s) for v,s in zip(c.U,u))
        return cls(a,u,M,d,cap)

def cells(g):
    """Integer sign cells; full-width left endpoints in [-M,M-d]."""
    ranges=[]
    for M,d in zip(g.M,g.d):
        a,b=-M,M-d
        opts=[]
        for lo,hi,s,t in [(a,min(b,-d-1),-1,-1),(max(a,-d),min(b,-1),-1,1),(max(a,0),b,1,1)]:
            if lo<=hi:opts.append((lo,hi,s,t))
        ranges.append(opts)
    yield from product(*ranges)

@dataclass(frozen=True)
class Affine:
    coeff:tuple
    const:Q
    def integer(self):
        D=lcm(*(x.denominator for x in (*self.coeff,self.const)))
        return tuple(int(x*D) for x in self.coeff),int(self.const*D),D

def affine_rows(c,g,cell):
    """Uncapped lower/upper row endpoints in actuation ticks on a sign cell."""
    out=[]
    for i in range(c.n):
        _,_,s,t=cell[i]
        scale=c.b[i]*g.delta[i]
        a=[-c.A[i][j]*g.alpha[j]/scale for j in range(c.n)]
        b=a.copy()
        a[i]-=c.rho[i]*g.alpha[i]*s/scale
        b[i]+=c.rho[i]*g.alpha[i]*t/scale
        lo=(-sum(min(Q(0),c.A[i][j]*g.alpha[j]*g.d[j]) for j in range(c.n) if j!=i)-c.eta[i]+c.W[i])/scale
        hi=(-c.A[i][i]*g.alpha[i]*g.d[i]-sum(max(Q(0),c.A[i][j]*g.alpha[j]*g.d[j]) for j in range(c.n) if j!=i)
            +c.rho[i]*g.alpha[i]*t*g.d[i]+c.eta[i]-c.W[i])/scale
        out.append((Affine(tuple(a),lo),Affine(tuple(b),hi)))
    return tuple(out)

def periods(rows,n):
    return tuple(lcm(*(a.coeff[j].denominator for pair in rows for a in pair)) for j in range(n))

def boundary(lo,hi,T):
    """Union of extremal points of every residue class modulo T."""
    N=hi-lo+1
    if N<=2*T:return range(lo,hi+1)
    return tuple(range(lo,lo+T))+tuple(range(hi-T+1,hi+1))

def direct_rows(c,g,L,H=None):
    """Direct rational oracle, independent of the affine/sign-cell compiler."""
    if H is None:H=tuple(l+d for l,d in zip(L,g.d))
    x=tuple(l*a for l,a in zip(L,g.alpha));y=tuple(h*a for h,a in zip(H,g.alpha))
    lows=[];highs=[]
    for i in range(c.n):
        ml=sum(min(c.A[i][j]*x[j],c.A[i][j]*y[j]) for j in range(c.n) if j!=i)
        mh=sum(max(c.A[i][j]*x[j],c.A[i][j]*y[j]) for j in range(c.n) if j!=i)
        lows.append(max(-c.U[i],(-c.A[i][i]*x[i]-ml-c.rho[i]*abs(x[i])-c.eta[i]+c.W[i])/c.b[i]))
        highs.append(min(c.U[i],(-c.A[i][i]*y[i]-mh+c.rho[i]*abs(y[i])+c.eta[i]-c.W[i])/c.b[i]))
    return tuple(lows),tuple(highs)

def direct_box(c,g,L,H=None):
    lo,hi=direct_rows(c,g,L,H)
    a=tuple(ceil(x/d) for x,d in zip(lo,g.delta));b=tuple(floor(x/d) for x,d in zip(hi,g.delta))
    if any(x>y for x,y in zip(a,b)):return None,a,b,None
    k=tuple(max(x,min(0,y)) for x,y in zip(a,b))
    return sum((w*d*abs(v) for w,d,v in zip(c.gamma,g.delta,k)),Q(0)),a,b,k

def cert_dict(status,required,witness,checked,total,boxes,**kw):
    return {"status":status,"required_budget":None if required is None else str(required),"witness":witness,
            "checked_vertices":checked,"candidate_vertices":total,"maximal_boxes":boxes,**kw}

def certify(c,alpha,delta,*,max_vertices=2_000_000,declared_budget=None):
    """Necessary/sufficient finite-family admission without enumerating all boxes.

    Finite exact computations; certificates are conditional on model assumptions.
    All candidates are evaluated unless the limit prevents proof or infeasibility
    is witnessed. A maximizing vertex and integer intervals are returned.
    """
    g=Grid.create(c,alpha,delta)
    size=prod(2*M-d+1 for M,d in zip(g.M,g.d))
    spec=[];total=0
    for cell in cells(g):
        rows=affine_rows(c,g,cell);T=periods(rows,c.n)
        length=prod(min(hi-lo+1,2*t) for (lo,hi,_,_),t in zip(cell,T))
        total+=length
        if total>max_vertices:return cert_dict("inconclusive",None,None,0,None,size,reason="candidate limit exceeded")
        spec.append((cell,tuple((a.integer(),b.integer()) for a,b in rows),T,length))
    weight=tuple(w*d for w,d in zip(c.gamma,g.delta));D=lcm(*(v.denominator for v in weight))
    wi=tuple(int(v*D) for v in weight)
    best=-1; witness=None;checked=0;bad=None
    for cell,rows,T,length in spec:
        points=[boundary(lo,hi,t) for (lo,hi,_,_),t in zip(cell,T)]
        for L in product(*points):
            checked+=1
            a=[];b=[]
            for i,((ac,a0,ad),(bc,b0,bd)) in enumerate(rows):
                av=a0+sum(x*y for x,y in zip(ac,L));bv=b0+sum(x*y for x,y in zip(bc,L))
                a.append(max(-g.cap[i],-((-av)//ad)))
                b.append(min(g.cap[i],bv//bd))
            if any(x>y for x,y in zip(a,b)):
                bad={"L":list(L),"H":[x+d for x,d in zip(L,g.d)],"lower_ticks":a,"upper_ticks":b,
                     "empty_rows":[i for i in range(c.n) if a[i]>b[i]]}
                # Independent rational witness validation: never trust the affine compiler alone.
                val,aa,bb,k=direct_box(c,g,L)
                if val is not None or list(aa)!=a or list(bb)!=b:raise ArithmeticError("witness mismatch")
                return cert_dict("infeasible",None,bad,checked,total,size,reason="empty quantized row")
            k=[max(x,min(0,y)) for x,y in zip(a,b)]
            cost=sum(w*abs(x) for w,x in zip(wi,k))
            if cost>best:
                best=cost;witness={"L":list(L),"H":[x+d for x,d in zip(L,g.d)],"lower_ticks":a,"upper_ticks":b,"action_ticks":k}
    if checked!=total or witness is None:raise ArithmeticError("candidate count mismatch")
    v=Q(best,D)
    val,a,b,k=direct_box(c,g,witness["L"])
    if val!=v or list(a)!=witness["lower_ticks"] or list(b)!=witness["upper_ticks"] or list(k)!=witness["action_ticks"]:
        raise ArithmeticError("maximizing witness mismatch")
    admissible=None if declared_budget is None else v<=q(declared_budget)
    return cert_dict("finite",v,witness,checked,total,size,admitted=admissible,
                     cells=len(spec),periods=[{"bounds":[list(x[:2]) for x in cell],"periods":list(T),"vertices":length} for cell,_,T,length in spec])

def exhaustive(c,alpha,delta,*,all_widths=False,max_boxes=200_000):
    g=Grid.create(c,alpha,delta)
    ranges=[range(-M,M-d+1) for M,d in zip(g.M,g.d)]
    total=prod(map(len,ranges))
    if all_widths:total=prod(sum(2*M-w+1 for w in range(d+1)) for M,d in zip(g.M,g.d))
    if total>max_boxes:return {"status":"inconclusive","required_budget":None,"evaluations":0,"boxes":total}
    best=Q(0);count=0
    pairs=(product(*[[(l,l+w) for w in range(d+1) for l in range(-M,M-w+1)] for M,d in zip(g.M,g.d)])
           if all_widths else ((tuple((l,l+d) for l,d in zip(L,g.d))) for L in product(*ranges)))
    for box in pairs:
        count+=1
        L,H=zip(*box)
        v,*_=direct_box(c,g,L,H)
        if v is None:return {"status":"infeasible","required_budget":None,"evaluations":count,"boxes":total}
        best=max(best,v)
    return {"status":"finite","required_budget":str(best),"evaluations":count,"boxes":total}

def continuous_budget(c,alpha):
    """Exact real-input budget for the SAME finite state-information family."""
    g=Grid.create(c,alpha,1)
    best=Q(0);checked=0
    for cell in cells(g):
        for L in product(*[sorted({a,b}) for a,b,_,_ in cell]):
            checked+=1
            lo,hi=direct_rows(c,g,L)
            if any(a>b for a,b in zip(lo,hi)):return {"status":"infeasible","required_budget":None,"vertices":checked}
            best=max(best,sum((w*max(Q(0),a,-b) for w,a,b in zip(c.gamma,lo,hi)),Q(0)))
    return {"status":"finite","required_budget":str(best),"vertices":checked}

def precision_design(c,alpha,budget,lower,upper,*,weights=None,max_vertices=2_000_000,max_profiles=100_000):
    """Exact finite search for minimum weighted sum of fractional bits.
    All earlier cost levels must be conclusively rejected; limits yield inconclusive.
    This optimizes fractional resolution, not total hardware word length.
    """
    n=c.n
    lower=tuple(lower);upper=tuple(upper)
    if len(lower)!=n or len(upper)!=n or any(type(a) is not int or type(b) is not int or not 0<=a<=b for a,b in zip(lower,upper)):raise ValueError("bit bounds")
    costs=tuple(map(q,weights or [1]*n))
    if len(costs)!=n or any(w<=0 for w in costs):raise ValueError("bit costs")
    num=prod(b-a+1 for a,b in zip(lower,upper))
    if num>max_profiles:return {"status":"inconclusive","reason":"profile limit"}
    trials=[];unknown=False
    for k in sorted(product(*[range(a,b+1) for a,b in zip(lower,upper)]),key=lambda v:(sum(w*t for w,t in zip(costs,v)),v)):
        p=certify(c,alpha,[Q(1,1<<t) for t in k],max_vertices=max_vertices,declared_budget=budget)
        trials.append({"bits":list(k),"status":p["status"],"required_budget":p["required_budget"],"admitted":p.get("admitted"),
                       "checked_vertices":p["checked_vertices"]})
        if p["status"]=="inconclusive":unknown=True
        if p.get("admitted") is True:
            return {"status":"inconclusive" if unknown else "optimal","bits":list(k),"cost":str(sum(w*t for w,t in zip(costs,k))),
                    "certificate":p,"trials":trials}
    return {"status":"inconclusive" if unknown else "infeasible","trials":trials}

def verify_certificate(c,alpha,delta,certificate,*,max_vertices=2_000_000):
    """Independent exact replay using direct rational row evaluation.
    It recomputes periods from analytic slopes, not the affine integer evaluator.
    For infeasibility, a single valid box with an empty row suffices.
    A finite certificate requires every residue vertex to be replayed.
    """
    g=Grid.create(c,alpha,delta)
    status=certificate.get("status")
    if status not in ("finite","infeasible"):return False
    w=certificate.get("witness")
    if not isinstance(w,dict):return False
    L=w.get("L");H=w.get("H")
    if not isinstance(L,list) or not isinstance(H,list) or len(L)!=c.n or len(H)!=c.n:return False
    if any(type(l) is not int or type(h) is not int or not -M<=l<=h<=M or h-l!=d for l,h,M,d in zip(L,H,g.M,g.d)):return False
    val,a,b,k=direct_box(c,g,L,H)
    if list(a)!=w.get("lower_ticks") or list(b)!=w.get("upper_ticks"):return False
    if status=="infeasible":
        return val is None and certificate.get("required_budget") is None
    if val is None or str(val)!=certificate.get("required_budget") or list(k)!=w.get("action_ticks"):return False
    total=0;worst=Q(0)
    for cell in cells(g):
        T=[]
        for j in range(c.n):
            denominators=[]
            for i in range(c.n):
                scale=g.alpha[j]/(c.b[i]*g.delta[i])
                if i==j:
                    denominators.extend(((-c.A[i][j]-c.rho[i]*cell[i][2])*scale,
                                         (-c.A[i][j]+c.rho[i]*cell[i][3])*scale))
                else:denominators.append(-c.A[i][j]*scale)
            T.append(lcm(*(x.denominator for x in denominators)))
        total+=prod(min(hi-lo+1,2*t) for (lo,hi,_,_),t in zip(cell,T))
        if total>max_vertices:return False
        for L2 in product(*[boundary(lo,hi,t) for (lo,hi,_,_),t in zip(cell,T)]):
            v,*_=direct_box(c,g,L2)
            if v is None or v>val:return False
            worst=max(worst,v)
    return worst==val and total==certificate.get("candidate_vertices")==certificate.get("checked_vertices")
