"""Replay saved 16-bit certificate cases independently with exact arithmetic."""
import json
from pathlib import Path
from fractions import Fraction as Q
from edab.certify import Model,load,verify_certificate
ROOT=Path(__file__).resolve().parent
cert=json.loads((ROOT/"results/certificates.json").read_text())
for name in ("original","positive_margin","three_state"):
    c=Model.read(load(ROOT/"examples"/(name+".json")))
    p=cert[name+"_16"]["digital"]
    assert verify_certificate(c,Q(1,65536),Q(1,65536),p),name
    print(name,"independent direct-rational replay passed",p["status"],p["required_budget"])
