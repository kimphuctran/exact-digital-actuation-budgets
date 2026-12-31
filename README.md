# Exact Digital Actuation Budgets (EDAB)

**English** · [Français](README.fr.md) · [Nederlands](README.nl.md) · [Tiếng Việt](README.vi.md)

Kim Phuc Tran. *Exact digital actuation budgets and finite precision certificates for robust quantized control*.

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, Da Nang, Vietnam

## Current reproducibility study

Start with the [reproduction guide](reproduction/README.md). The full study tests 480 systems over all allowed widths and compares 305 fixed-information decisions. At 16 fractional bits per observation endpoint the baseline needs 18 fractional bits per command channel. The solver supports unrestricted diagonal entries of the state matrix, prescribed command grids, dyadic existence and optimal allocation with or without bit ceilings. The dashboard and the results directory below document the original three-model benchmark.

    sh reproduction/reproduce.sh --no-plot

[Python API](edab/precision.py) · [CSV](reproduction/sweep.csv) · [JSON](reproduction/cross_check.json)


**Related research:** Kim Phuc Tran, *Exact actuation budgets for componentwise decay under interval state information*. Code: [exact-actuation-budgets](https://github.com/kimphuctran/exact-actuation-budgets). EDAB is a separate mathematical study of digital action existence and minimum shared budgets, not a PLC port or a republication of the continuous result.

EDAB computes the exact worst-box minimum weighted absolute actuation demand for rational coupled linear models with diagonal input gains, rectangular interval information and finite grid-valued actions. State endpoints and commands have independently chosen rational grid steps. A residue-class vertex theorem reduces a potentially enormous finite family to explicit extreme representatives. When any row contains no grid action, the algorithm returns a rational-checkable infeasibility witness. No increase in the resource budget can repair that row.

## Results dashboard

[Open the offline dashboard](docs/results-dashboard.html) after downloading or cloning the repository.

![Running EDAB results dashboard](docs/images/interface.webp)

The visual summary is generated from the recorded resolution sweep and exact certificate results. Regenerate the plot with `python -m pip install matplotlib numpy` followed by `python docs/plot_resolution.py`; the core exact solver remains standard-library-only.

## Reproduce

Python 3.10+; core, tests and experiments use only the standard library. Run from the repository root:

```bash
python -m unittest discover -s tests -v
python run_experiments.py
python verify_study.py
python -m edab examples/original.json --state-bits 16 --action-bits 16
python -m edab examples/positive_margin.json --state-bits 16 --action-bits 16
```

- `edab/certify.py`: exact rational model, residue-vertex algorithm, direct exhaustive oracle, independent certificate replay, fractional-precision design.
- `examples/`: public two-state baseline, positive-margin synthetic case, three-state disturbed model and an ordinary-vertex counterexample.
- `results/`: reproducible synthetic benchmarks, exact certificates, test logs and precision-search results.
- `tests/`: randomized and deterministic exact-arithmetic cross-checks. The original regression suite uses seed 20261218. See the reproduction guide for the full study.

## Observed results

At shared state/action step 2^-16:

| Case | Maximal information boxes | Residue candidates | Exact result |
|---|---:|---:|---|
| Original | 14,689,126,320 | 900 | Empty grid row (witness after 101 checks) |
| Positive margin | 14,689,126,320 | 900 | Minimum uniform budget 19661/16384 |
| Three-state disturbed | 1,855,471,170,723,841 | 13,824 | Minimum uniform budget 169985/131072 |

240 seeded small rational contracts matched the independent exhaustive oracle (107 finite, 133 infeasible); 91 also matched enumeration of all allowed widths. The three 16-bit certificates were independently replayed using direct rational row evaluation. At fixed state step 1/16, the positive-margin case has exact optimal fractional-bit allocation (4,5) over bits 0..6 for budget 1.25, requiring budget 39/32. This is fractional-resolution optimization, not total hardware word length.

## Scope and limitations

Results are exact for the declared nominal model and finite outward-grid information family, assuming the true state is enclosed. Lattice actions are not the complete IEEE binary32 alphabet. The number of residue points may be large for high dimensions or rational periods; explicit computation limits yield an inconclusive result, never a false certificate. This is a research-only mathematical and software package. No target PLC compilation, HIL, WCET, estimator soundness, equipment operation or industrial safety certification is claimed.
