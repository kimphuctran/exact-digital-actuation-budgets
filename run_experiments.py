"""Reproduce synthetic benchmark evidence. No hardware and no external solver."""
from pathlib import Path
from fractions import Fraction as Q
import csv,json,time
from edab.certify import Model,load,certify,continuous_budget,precision_design,exhaustive
ROOT=Path(__file__).resolve().parent
R=ROOT/"results";R.mkdir(exist_ok=True)
def write_csv(name,rows):
    with (R/name).open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def experiment():
    records=[];certs={}
    for name in ("original","positive_margin","three_state"):
        raw=load(ROOT/"examples"/(name+".json"));c=Model.read(raw)
        for k in (2,4,8,12,16,20,24):
            d=Q(1,2**k);t=time.perf_counter();a=certify(c,d,d,declared_budget=raw["budget"]);dt=time.perf_counter()-t
            real=continuous_budget(c,d);val=a["required_budget"]
            rec={"case":name,"state_bits":k,"action_bits":k,"status":a["status"],"required_budget":val,
                 "same_information_real_budget":real["required_budget"],"maximal_boxes":a["maximal_boxes"],
                 "candidate_vertices":a["candidate_vertices"],"checked_vertices":a["checked_vertices"],
                 "admitted":a.get("admitted"),"wall_seconds":f"{dt:.6f}"}
            if val is not None and real["required_budget"] is not None:assert Q(val)>=Q(real["required_budget"])
            records.append(rec);certs[f"{name}_{k}"]={"digital":a,"same_information_real":real}
    write_csv("resolution_sweep.csv",records)
    (R/"certificates.json").write_text(json.dumps(certs,indent=2)+"\n")
    c=Model.read(load(ROOT/"examples/positive_margin.json"));t=time.perf_counter()
    p=precision_design(c,Q(1,16),"1.25",[0,0],[6,6])
    p["wall_seconds"]=round(time.perf_counter()-t,6)
    (R/"precision_design.json").write_text(json.dumps(p,indent=2)+"\n")
    # Cross-check optimized versus exhaustive runtimes on small grids only.
    comparison=[]
    for n in ("original","positive_margin","three_state"):
        c=Model.read(load(ROOT/"examples"/(n+".json")))
        for k in (2,3,4,5):
            if n=="three_state" and k>3:continue
            d=Q(1,2**k);t=time.perf_counter();a=certify(c,d,d);ta=time.perf_counter()-t
            t=time.perf_counter();b=exhaustive(c,d,d);tb=time.perf_counter()-t
            assert (a["status"],a["required_budget"])==(b["status"],b["required_budget"])
            comparison.append({"case":n,"bits":k,"status":a["status"],"required_budget":a["required_budget"],
                               "residue_vertices":a["checked_vertices"],"exhaustive_evaluations":b["evaluations"],
                               "residue_seconds":f"{ta:.6f}","exhaustive_seconds":f"{tb:.6f}"})
    write_csv("exhaustive_comparison.csv",comparison)
    print("Resolution sweep:",len(records),"profiles; exhaustive comparisons:",len(comparison))
    print("Precision design:",p["status"],p.get("bits"),p.get("cost"))
    for rec in records:
        if rec["state_bits"]==16:print(rec)
if __name__=="__main__":experiment()
