# Exact Digital Actuation Budgets (EDAB)

**English** · [Français](README.fr.md) · [Nederlands](README.nl.md) · [Tiếng Việt](README.vi.md)

Kim Phuc Tran. *Exact digital actuation budgets and minimum command precision for robust control*.

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, 33 Xo Viet Nghe Tinh Street, Hoa Cuong Ward, Da Nang, Vietnam

## Manuscript and proofs

[Full paper](publication/dist/EDAB_Automatica_Manuscript.pdf) · [LaTeX](publication/dist/EDAB_Automatica_Source.zip) · [S1 · Code and data](publication/dist/EDAB_Automatica_S1.zip) · [S2 · Lean proofs](publication/dist/EDAB_Automatica_S2.zip) · [All files](publication/dist/EDAB_Automatica_Package.zip)

The eight Lean files contain 135 checked declarations. The guide links them to the eleven formal results and four examples. S1 runs the numerical comparisons separately.

[Proof guide](formal/README.md) · [Lean report](publication/Lean_report.txt) · [Numerical checks](publication/Numerical_report.txt)

## Project history

The idea began in 2013 with my research at Dong A University and the [Automatic Control Theory course](https://github.com/kimphuctran/automatic-control-theory) I taught at Phan Chau Trinh University. My research in 2016–2023 helped me refine the question. How precisely must a controller specify a command when its measurements are uncertain? In 2027, I completed and released the manuscript with the formal proofs and numerical checks shared here. — Kim Phuc Tran

## Current reproducibility study

Start with the [reproduction guide](reproduction/README.md). The full study tests 480 systems over all allowed widths and compares 305 fixed-information decisions. At 16 fractional bits per observation endpoint the baseline needs 18 fractional bits per command channel. The solver supports unrestricted diagonal entries of the state matrix, prescribed command grids, dyadic existence and optimal allocation with or without bit ceilings. The dashboard and the results directory below document the original three-model benchmark.

    sh reproduction/reproduce.sh --no-plot

[Python API](edab/precision.py) · [CSV](reproduction/sweep.csv) · [JSON](reproduction/cross_check.json)


The [real-input study](https://github.com/kimphuctran/exact-actuation-budgets) supplies the decay requirement and the two-state benchmark. EDAB studies how the available grid of commands changes both feasibility and the least shared budget.

EDAB computes the exact worst-box minimum weighted absolute actuation demand for rational coupled linear models with diagonal input gains, rectangular interval information and finite grid-valued actions. State endpoints and commands have independently chosen rational grid steps. A residue-class vertex theorem reduces a potentially enormous finite family to explicit extreme representatives. When any row contains no grid action, the algorithm returns a rational-checkable infeasibility witness. No increase in the resource budget can repair that row.

## Results dashboard

[Open the offline dashboard](docs/results-dashboard.html) after downloading or cloning the repository.

![Running EDAB results dashboard](docs/images/interface.webp)

The dashboard plots the stored thresholds at each resolution. Regenerate the plot with `python -m pip install matplotlib numpy` followed by `python docs/plot_resolution.py`; the core exact solver remains standard-library-only.

## Reproduce

Python 3.10+; core, tests and experiments use only the standard library. Run from the repository root:

```bash
python -m unittest discover -s tests -v
python run_experiments.py
python verify_study.py
python -m edab examples/original.json --state-bits 16 --action-bits 16
python -m edab examples/positive_margin.json --state-bits 16 --action-bits 16
```

- `edab/certify.py`: exact rational model, residue-vertex algorithm, direct exhaustive oracle, independent replay of row calculations, fractional-precision design.
- `examples/`: public two-state baseline, positive-margin synthetic case, three-state disturbed model and an ordinary-vertex counterexample.
- `results/`: reproducible synthetic benchmarks, exact thresholds, test logs and precision-search results.
- `tests/`: randomized and deterministic exact-arithmetic cross-checks. The original regression suite uses seed 20261218. See the reproduction guide for the full study.

## Observed results

At shared state/action step 2^-16:

| Case | Maximal information boxes | Residue candidates | Exact result |
|---|---:|---:|---|
| Original | 14,689,126,320 | 900 | Empty grid row (witness after 101 checks) |
| Positive margin | 14,689,126,320 | 900 | Minimum uniform budget 19661/16384 |
| Three-state disturbed | 1,855,471,170,723,841 | 13,824 | Minimum uniform budget 169985/131072 |

Independent enumeration agreed on all 240 small rational systems (107 finite, 133 infeasible). For 91 of these, a second comparison covered every permitted width. Direct rational row evaluation reproduced all three 16-bit decisions. At fixed state step 1/16, the positive-margin case has exact optimal fractional-bit allocation (4,5) over bits 0..6 for budget 1.25, requiring budget 39/32. The objective counts fractional bits.

## Scope and limitations

The analysis assumes that the reported box contains the state at actuation. The input alphabet is a uniform grid. Large dimensions or rational periods can make the candidate set expensive to search. If the solver reaches its computation limit, the decision remains open. A hardware implementation also needs separate checks for sensor timing, rounding and overflow.
