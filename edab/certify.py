"""Exact residue-vertex certificates for quantized componentwise decay.

Python standard library only. Exact rational point parameters; no physical I/O.
Budget None with status 'infeasible' means an empty quantized row; status
'inconclusive' means the explicit computation limit was reached.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
import json
from pathlib import Path

def q(x):
    if isinstance(x,bool) or not isinstance(x,(int,str,Q)):raise ValueError("use exact rational strings/integers")
    return Q(x)

def _budget(value):
    p = q(value)
    if p < 0:
        raise ValueError("budget must be nonnegative")
    return p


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
    # For replay of old finite records whose decision had no embedded budget.
    # This never changes the threshold computation or supplies a design budget.
    source_budget: Q | None = field(default=None, repr=False, compare=False)
    @property
    def n(self):return len(self.b)
    @classmethod
    def read(cls,raw):
        p=raw["plant"] if "plant" in raw else raw
        fields=("b","X","W","rho","eta","rbar","gamma","U")
        source_budget = raw.get("budget")
        obj=cls(tuple(tuple(map(q,row)) for row in p["A"]),*(tuple(map(q,p[k])) for k in fields),
                source_budget=None if source_budget is None else _budget(source_budget))
        n=obj.n
        if n<1 or len(obj.A)!=n or any(len(row)!=n for row in obj.A) or any(len(getattr(obj,k))!=n for k in fields):
            raise ValueError("dimension mismatch")
        for i in range(n):
            if not (obj.b[i]>0 and obj.X[i]>0 and obj.gamma[i]>0 and 0<=obj.rho[i]<1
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
        # Select maximizer of -Aii*x-rho*|x| and minimizer of
        # -Aii*x+rho*|x|. A triple represents x=alpha*(slope*l+offset)
        # and a sign fixed throughout this cell, including zero endpoints.
        diag, rho = c.A[i][i], c.rho[i]
        left, right = (1, 0, s), (1, g.d[i], t)
        if diag >= rho:
            low, high = left, right
        elif diag <= -rho:
            low, high = right, left
        else:
            low = high = right if t < 0 else left if s > 0 else (0, 0, 1)
        ls, loff, lsign = low
        hs, hoff, hsign = high
        scale=c.b[i]*g.delta[i]
        a=[-c.A[i][j]*g.alpha[j]/scale for j in range(c.n)]
        b=a.copy()
        lower_factor = (-diag - rho*lsign) * g.alpha[i]
        upper_factor = (-diag + rho*hsign) * g.alpha[i]
        a[i] = lower_factor * ls / scale
        b[i] = upper_factor * hs / scale
        contributions = [c.A[i][j]*g.alpha[j]*g.d[j] for j in range(c.n) if j != i]
        lo = (lower_factor*loff - sum(min(0, v) for v in contributions)
              - c.eta[i] + c.W[i]) / scale
        hi = (upper_factor*hoff - sum(max(0, v) for v in contributions)
              + c.eta[i] - c.W[i]) / scale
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
        # Each signed residual is affine on the two sides of zero.
        points = (x[i], y[i], Q(0)) if x[i] < 0 < y[i] else (x[i], y[i])
        low = max(-c.A[i][i]*v - c.rho[i]*abs(v) for v in points)
        high = min(-c.A[i][i]*v + c.rho[i]*abs(v) for v in points)
        lows.append(max(-c.U[i], (low - ml - c.eta[i] + c.W[i]) / c.b[i]))
        highs.append(min(c.U[i], (high - mh + c.eta[i] - c.W[i]) / c.b[i]))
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
    """Necessary/sufficient finite-family admission on residue vertices.

    Finite exact computations; certificates are conditional on model assumptions.
    All candidates are evaluated unless the limit prevents proof or infeasibility
    is witnessed. A maximizing vertex and integer intervals are returned.
    """
    budget = None if declared_budget is None else _budget(declared_budget)
    embedded = None if budget is None else str(budget)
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
                return cert_dict("infeasible", None, bad, checked, total, size,
                                 reason="empty quantized row", declared_budget=embedded,
                                 admitted=None if budget is None else False)
            k=[max(x,min(0,y)) for x,y in zip(a,b)]
            cost=sum(w*abs(x) for w,x in zip(wi,k))
            if cost>best:
                best=cost;witness={"L":list(L),"H":[x+d for x,d in zip(L,g.d)],"lower_ticks":a,"upper_ticks":b,"action_ticks":k}
    if checked!=total or witness is None:raise ArithmeticError("candidate count mismatch")
    v=Q(best,D)
    val,a,b,k=direct_box(c,g,witness["L"])
    if val!=v or list(a)!=witness["lower_ticks"] or list(b)!=witness["upper_ticks"] or list(k)!=witness["action_ticks"]:
        raise ArithmeticError("maximizing witness mismatch")
    admissible=None if budget is None else v<=budget
    return cert_dict("finite",v,witness,checked,total,size,admitted=admissible,declared_budget=embedded,
                     cells=len(spec),periods=[{"bounds":[list(x[:2]) for x in cell],"periods":list(T),"vertices":length} for cell,_,T,length in spec])

def exhaustive(c,alpha,delta,*,all_widths=False,max_boxes=200_000):
    g=Grid.create(c,alpha,delta)
    ranges=[range(-M,M-d+1) for M,d in zip(g.M,g.d)]
    # len(range(...)) overflows at large resolutions, even before a limit check.
    total = prod(2*M-d+1 for M,d in zip(g.M,g.d))
    if all_widths:
        total = prod((d+1)*(2*M+1) - d*(d+1)//2 for M,d in zip(g.M,g.d))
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
    budget = _budget(budget)
    alpha = Grid.create(c, alpha, 1).alpha
    costs = (Q(1),) * n if weights is None else tuple(map(q,weights))
    if len(costs)!=n or any(w<=0 for w in costs):raise ValueError("bit costs")
    num=prod(b-a+1 for a,b in zip(lower,upper))
    if num>max_profiles:return {"status":"inconclusive","reason":"profile limit"}
    trials=[]; first_unknown_cost=None
    for k in sorted(product(*[range(a,b+1) for a,b in zip(lower,upper)]),key=lambda v:(sum(w*t for w,t in zip(costs,v)),v)):
        p=certify(c,alpha,[Q(1,1<<t) for t in k],max_vertices=max_vertices,declared_budget=budget)
        trials.append({"bits":list(k),"status":p["status"],"required_budget":p["required_budget"],"admitted":p.get("admitted"),
                       "checked_vertices":p["checked_vertices"]})
        cost = sum(w*t for w,t in zip(costs,k))
        if p["status"]=="inconclusive" and first_unknown_cost is None:
            first_unknown_cost = cost
        if p.get("admitted") is True:
            unknown_cheaper = first_unknown_cost is not None and first_unknown_cost < cost
            return {"status":"inconclusive" if unknown_cheaper else "optimal","bits":list(k),"cost":str(cost),
                    "certificate":p,"trials":trials}
    return {"status":"inconclusive" if first_unknown_cost is not None else "infeasible","trials":trials}

def _replay_periods(c, g, cell):
    """Derive translation periods independently of the affine compiler."""
    result = []
    for j in range(c.n):
        slopes = []
        for i in range(c.n):
            scale = g.alpha[j] / (c.b[i] * g.delta[i])
            if i != j:
                slopes.append(-c.A[i][j] * scale)
            else:
                a, r = -c.A[i][i], c.rho[i]
                if cell[i][2] == cell[i][3]:
                    slopes.extend(((a-r)*scale, (a+r)*scale))
                else:
                    # On the crossing cell the two slopes coincide.
                    common = min(0, a+r) + max(0, a-r)
                    slopes.append(common * scale)
        result.append(lcm(*(x.denominator for x in slopes)))
    return result


def _same_record(given, expected):
    """Check all JSON fields with exact scalar types, including bool vs int."""
    if type(given) is not type(expected):
        return False
    if isinstance(expected, dict):
        return given.keys() == expected.keys() and all(
            _same_record(given[k], v) for k, v in expected.items())
    if isinstance(expected, list):
        return len(given) == len(expected) and all(
            _same_record(x, y) for x, y in zip(given, expected))
    return given == expected


def verify_certificate(c, alpha, delta, certificate, *, max_vertices=2_000_000,
                       declared_budget=None):
    """Replay the complete canonical record using direct rational arithmetic.

    Supply declared_budget to bind the decision to an independently known
    budget. Otherwise, a new record is checked against its embedded budget.
    Historical finite records with a Boolean decision require the original
    budget from Model.read or the declared_budget keyword. Historical failures
    certify an empty row independently of the budget. A failure returns False
    for an inconclusive, altered, malformed or over-limit record.
    """
    if type(certificate) is not dict:
        return False
    status = certificate.get("status")
    if status not in ("finite", "infeasible"):
        return False
    expected_budget = None if declared_budget is None else _budget(declared_budget)
    legacy = "declared_budget" not in certificate
    if legacy:
        budget = expected_budget
        if status == "finite" and certificate.get("admitted") is not None and budget is None:
            budget = c.source_budget
            if budget is None:
                return False
    else:
        raw = certificate["declared_budget"]
        try:
            budget = None if raw is None else _budget(raw)
        except (ValueError, TypeError, ZeroDivisionError):
            return False
        if expected_budget is not None and budget != expected_budget:
            return False

    g = Grid.create(c, alpha, delta)
    size = prod(2*M-d+1 for M,d in zip(g.M,g.d))
    if certificate.get("maximal_boxes") != size:
        return False
    total, checked = 0, 0
    best, witness = None, None
    failed = False
    metadata = []
    for cell in cells(g):
        T = _replay_periods(c, g, cell)
        count = prod(min(hi-lo+1, 2*t) for (lo, hi, _, _), t in zip(cell, T))
        total += count
        if total > max_vertices:
            return False
        if failed:
            # The first empty row ends the scan, but the full count remains part
            # of the record and uses all cells, including those after failure.
            continue
        metadata.append(dict(bounds=[list(x[:2]) for x in cell], periods=T, vertices=count))
        axes = [boundary(lo, hi, t) for (lo, hi, _, _), t in zip(cell, T)]
        for L in product(*axes):
            checked += 1
            v, lower, upper, ticks = direct_box(c, g, L)
            if v is not None and best is not None and v <= best:
                continue
            witness = dict(L=list(L), H=[l+d for l,d in zip(L,g.d)],
                           lower_ticks=list(lower), upper_ticks=list(upper))
            if v is None:
                if status != "infeasible":
                    return False
                witness["empty_rows"] = [i for i in range(c.n) if lower[i] > upper[i]]
                failed = True
                break
            best = v
            witness["action_ticks"] = list(ticks)
    if failed:
        record = cert_dict("infeasible", None, witness, checked, total, size,
                           reason="empty quantized row")
    else:
        if status != "finite" or checked != total or best is None:
            return False
        record = cert_dict("finite", best, witness, checked, total, size,
                           cells=len(metadata), periods=metadata,
                           admitted=None if budget is None else best <= budget)
    if not legacy:
        record["declared_budget"] = None if budget is None else str(budget)
        if failed:
            record["admitted"] = None if budget is None else False
    return _same_record(certificate, record)
