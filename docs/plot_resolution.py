"""Render exact budget and residue-candidate records from the resolution sweep."""
from pathlib import Path
from fractions import Fraction
import csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
ROOT=Path(__file__).resolve().parents[1]
def main():
    with (ROOT/"results/resolution_sweep.csv").open(newline="") as stream:rows=list(csv.DictReader(stream))
    fig,ax=plt.subplots(1,2,figsize=(12,5),layout="constrained")
    colors=["#bc713e","#087e7e","#50738c"]
    for case,color in zip(("original","positive_margin","three_state"),colors):
        r=sorted([x for x in rows if x["case"]==case],key=lambda x:int(x["state_bits"]))
        bits=[int(x["state_bits"]) for x in r];label=case.replace("_"," ")
        budget=[float(Fraction(x["required_budget"])) if x["status"]=="finite" else np.nan for x in r]
        real=[float(Fraction(x["same_information_real_budget"])) for x in r]
        ax[0].plot(bits,real,"--",c=color,alpha=.7,label=label+" (real)")
        if np.isfinite(budget).any():ax[0].plot(bits,budget,"o-",c=color,label=label+" (digital)")
        ax[1].plot(bits,[int(x["maximal_boxes"]) for x in r],"--",c=color,alpha=.7,label=label+" (boxes)")
        ax[1].plot(bits,[int(x["candidate_vertices"]) for x in r],"o-",c=color,label=label+" (candidates)")
    ax[0].set(xlabel="Shared fractional bits",ylabel="Uniform resource budget",title="Exact digital budget and real-action reference")
    ax[0].legend(frameon=False,fontsize=8)
    ax[1].set_yscale("log");ax[1].set(xlabel="Shared fractional bits",ylabel="Count (log scale)",title="Maximal boxes versus residue candidates");ax[1].legend(frameon=False,fontsize=8)
    for a in ax:a.spines[["top","right"]].set_visible(False);a.grid(alpha=.18)
    fig.suptitle("Exact digital actuation budgets · resolution sweep",fontsize=18,fontweight="bold")
    fig.get_layout_engine().set(rect=(0,.06,1,.94));fig.text(.5,.015,"Missing digital budget means an empty quantized row, not zero budget. Rational values plotted as floating-point previews.",ha="center",fontsize=10)
    path=ROOT/"docs/images/resolution-sweep.png";path.parent.mkdir(parents=True,exist_ok=True);fig.savefig(path,dpi=150,bbox_inches="tight")
if __name__=="__main__":main()
