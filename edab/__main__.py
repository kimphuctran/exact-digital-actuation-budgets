import argparse,json
from fractions import Fraction
from .certify import Model, load, certify
p=argparse.ArgumentParser(description="Exact residue-vertex certificate")
p.add_argument("model");p.add_argument("--state-bits",type=int,required=True);p.add_argument("--action-bits",type=int,required=True)
p.add_argument("--max-vertices",type=int,default=2000000)
a=p.parse_args()
raw=load(a.model)
if min(a.state_bits,a.action_bits)<0:raise ValueError("negative fractional bits")
print(json.dumps(certify(Model.read(raw),Fraction(1,2**a.state_bits),Fraction(1,2**a.action_bits),
                         max_vertices=a.max_vertices,declared_budget=raw.get("budget")),indent=2))
