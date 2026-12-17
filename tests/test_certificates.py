"""Independent exhaustive comparison, witness checks and edge cases."""
import unittest,random
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from edab.certify import Model,Grid,certify,exhaustive,continuous_budget,precision_design,direct_box,direct_rows,load,cells,affine_rows,periods,boundary,verify_certificate
ROOT=Path(__file__).resolve().parents[1]
def compare(a,b):
    return (a["status"],a["required_budget"])==(b["status"],b["required_budget"])

def model_random(rng,n,case):
    A=[[Q(1) if i==j else Q(rng.randint(-2,2),4) for j in range(n)] for i in range(n)]
    b=[rng.choice([Q(1),Q(1,2),Q(3,2)]) for _ in range(n)]
    rho=[rng.choice([Q(0),Q(1,2),Q(3,4)]) for _ in range(n)]
    rbar=[rng.choice([Q(0),Q(1,8),Q(1,4),Q(1,2),Q(1)]) for _ in range(n)]
    W=[rng.choice([Q(0),Q(1,16)]) for _ in range(n)]
    # Rich positive-margin and infeasible families, with nonuniform caps.
    eta=[(1-rho[i])*rng.choice([Q(0),Q(1,2),Q(3,4),Q(1)]) for i in range(n)]
    gamma=[rng.choice([Q(1,2),Q(1),Q(3,2)]) for _ in range(n)]
    U=[rng.choice([Q(0),Q(1,2),Q(1),Q(2),Q(3)]) for _ in range(n)]
    if case%3==0:
        A=[[Q(1) if i==j else Q(0) for j in range(n)] for i in range(n)]
        eta=[1-r for r in rho];rbar=[Q(1,16)]*n;U=[Q(3)]*n;W=[Q(0)]*n
    return Model.read(dict(A=A,b=b,X=[1]*n,W=W,rho=rho,eta=eta,rbar=rbar,gamma=gamma,U=U))

class ExactCertificateTests(unittest.TestCase):
    def test_reference_cases(self):
        c=Model.read(load(ROOT/"examples/original.json"))
        a=certify(c,Q(1,65536),Q(1,65536))
        self.assertEqual(a["status"],"infeasible")
        self.assertTrue(a["witness"]["empty_rows"])
        self.assertEqual(a["maximal_boxes"],14689126320)
        d=Model.read(load(ROOT/"examples/positive_margin.json"))
        a=certify(d,Q(1,65536),Q(1,65536),declared_budget="1.25")
        self.assertEqual(a["required_budget"],"19661/16384")
        self.assertTrue(a["admitted"]);self.assertEqual(a["checked_vertices"],900)
        self.assertEqual(continuous_budget(d,Q(1,65536))["status"],"finite")
    def test_ordinary_vertices_miss_interior_residue(self):
        c=Model.read(load(ROOT/"examples/residue_counterexample.json"))
        g=Grid.create(c,1,1)
        for t in (-5,-1,0,5):
            self.assertIsNotNone(direct_box(c,g,[t])[0])
        self.assertIsNone(direct_box(c,g,[-2])[0])
        cert=certify(c,1,1)
        self.assertEqual(cert["status"],"infeasible")
        self.assertTrue(verify_certificate(c,1,1,cert))
    def test_independent_replay_and_tamper(self):
        c=Model.read(load(ROOT/"examples/positive_margin.json"))
        cert=certify(c,Q(1,65536),Q(1,65536))
        self.assertTrue(verify_certificate(c,Q(1,65536),Q(1,65536),cert))
        cert["required_budget"]="0"
        self.assertFalse(verify_certificate(c,Q(1,65536),Q(1,65536),cert))
    def test_residue_extrema(self):
        for lo in range(-8,9):
            for hi in range(lo,lo+18):
                for T in range(1,12):
                    groups={}
                    for x in range(lo,hi+1):groups.setdefault(x%T,[]).append(x)
                    want={x for vals in groups.values() for x in (min(vals),max(vals))}
                    self.assertEqual(set(boundary(lo,hi,T)),want)
    def test_all_widths_and_independent_oracle(self):
        rng=random.Random(20261218)
        finite=bad=0;full=0
        for k in range(240):
            n=rng.choice([1,2,2,3])
            c=model_random(rng,n,k)
            alpha=[Q(1,rng.choice([1,2,4,8])) for _ in range(n)]
            delta=[Q(1,rng.choice([1,2,4,8,16])) for _ in range(n)]
            a=certify(c,alpha,delta);b=exhaustive(c,alpha,delta,max_boxes=100000)
            self.assertTrue(compare(a,b),(k,a,b))
            if a["status"]=="finite":
                finite+=1
                real=continuous_budget(c,alpha)
                self.assertEqual(real["status"],"finite")
                self.assertGreaterEqual(Q(a["required_budget"]),Q(real["required_budget"]))
            else:bad+=1
            if n<=2 and k<120:
                s=exhaustive(c,alpha,delta,all_widths=True,max_boxes=100000)
                self.assertTrue(compare(a,s),(k,a,s));full+=1
            # Every original proof witness independently re-evaluated.
            g=Grid.create(c,alpha,delta);v,lo,hi,k0=direct_box(c,g,a["witness"]["L"])
            self.assertEqual(list(lo),a["witness"]["lower_ticks"]);self.assertEqual(list(hi),a["witness"]["upper_ticks"])
            if v is not None:
                self.assertEqual(str(v),a["required_budget"])
                # Independent physical vertex test over the witnessed box, including own-state zero.
                L=a["witness"]["L"];H=a["witness"]["H"];u=[x*d for x,d in zip(k0,g.delta)]
                xpts=[]
                for l,h,d in zip(L,H,g.alpha):
                    xs={l*d,h*d}
                    if l<=0<=h:xs.add(Q(0))
                    xpts.append(sorted(xs))
                for x in product(*xpts):
                    for i in range(n):
                        z=sum(v*w for v,w in zip(c.A[i],x))+c.b[i]*u[i]
                        self.assertLessEqual(abs(z)+c.W[i],c.rho[i]*abs(x[i])+c.eta[i])
        print(f"random contracts: 240; finite={finite}; infeasible={bad}; all-width independent checks={full}")
        self.assertGreater(finite,30);self.assertGreater(bad,30)
    def test_nested_action_refinement_at_fixed_information(self):
        c=Model.read(load(ROOT/"examples/positive_margin.json"))
        previous=None
        for k in range(8):
            a=certify(c,Q(1,16),Q(1,2**k))
            if a["status"]=="finite":
                value=Q(a["required_budget"])
                if previous is not None:self.assertLessEqual(value,previous)
                previous=value
            elif previous is not None:self.fail("nested refinement lost feasible action")
    def test_precision_search_optimality(self):
        c=Model.read(load(ROOT/"examples/positive_margin.json"))
        a=precision_design(c,Q(1,16),"1.25",[0,0],[6,6])
        self.assertEqual(a["status"],"optimal")
        best=sum(a["bits"])
        for x,y in product(range(7),repeat=2):
            if x+y<best:
                b=exhaustive(c,Q(1,16),[Q(1,2**x),Q(1,2**y)])
                self.assertTrue(b["status"]=="infeasible" or Q(b["required_budget"])>Q("1.25"))
    def test_limits_and_aligned_domain(self):
        c=Model.read(load(ROOT/"examples/positive_margin.json"))
        self.assertEqual(certify(c,Q(1,16),Q(1,16),max_vertices=1)["status"],"inconclusive")
        bad=Model.read(dict(A=[[1]],b=[1],X=["1/3"],W=[0],rho=["1/2"],eta=["1/8"],rbar=[0],gamma=[1],U=[1]))
        with self.assertRaises(ValueError):certify(bad,Q(1,16),Q(1,16))
        with self.assertRaises(ValueError):Model.read(dict(A=[[1.0]],b=[1],X=[1],W=[0],rho=[0],eta=[0],rbar=[0],gamma=[1],U=[1]))

if __name__=="__main__":unittest.main(verbosity=2)
