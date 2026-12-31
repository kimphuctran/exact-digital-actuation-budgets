# Exact digital actuation budgets and finite precision certificates for robust quantized control

Kim Phuc Tran

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, Da Nang, Vietnam

## Reproducing the study

Run the following command at the root of S1 or of the repository. Use Python 3.10 or later and a POSIX shell. All checks use the Python standard library. The reference run used Python 3.12.16 and Matplotlib 3.10.8. No network, proprietary solver or equipment is needed.

    sh reproduction/reproduce.sh --no-plot

To include Figure 1, use an environment with Matplotlib installed and run

    sh reproduction/reproduce.sh

On other platforms run the Python commands in reproduce.sh in the same order, with assertions enabled. The scripts replace the local result files in reproduction/. The full run also writes figures/Figure_1.pdf. For a comparison with the distributed records, work on a copy. PDF byte sequences may depend on the plotting library and fonts. The underlying counts and fractions are deterministic.

## What to check

| Program | Record or expected result |
|---|---|
| verify.py | sweep.csv and sweep.json cover four models at seven resolutions. Blank digital cells denote empty rows. all_widths.csv lists all 480 systems. validation.json records the decision checks and 49 bounded allocations. |
| verify_precision.py | unrestricted_precision.json contains all 55 profiles of cost at most 9, with (4,5) uniquely feasible. |
| test_regressions.py | Tests include equal slopes, corners, fixed information, a compulsory non-dyadic value and half-step erosion. |
| verify_all_boxes.py | all_boxes.json records 52 two-state problems, 14,568 boxes and 4,373,664 box–command pairs. An integer-scaled test uses the plant inequalities on grid points and disturbance extrema. |
| verify_bit_caps.py | Enumerates the 18 allocations with ceilings (2,5). Their only feasible allocation costs 27 at unit prices (1,5). |
| cross_check.py | cross_check.json compares 480 solver records and 28 sweeps with the separate implementation. It also checks 125 fixed-information cases and 180 extra cases with longer axes. |
| refinement.py | refinement.json records failures immediately below the least common command precisions 5, 10 and 18 at fixed observation precisions 4, 8 and 16. |
| plot.py | Reads sweep.csv and plots exact counts and gaps, converting to floating point only for drawing. |

The 480 instances are generated in order with seed 20261231. The 120 random cutoff cases use 80617. The additional 180 cases use 41769. The five structured cases are defined in verify.py. Counts in the different experiments refer to different test designs and should not be pooled into one sample. All data are synthetic.

## Using the library

    from fractions import Fraction as Q
    import edab
    c = edab.Model.read(edab.load("examples/original.json"))
    a, d, p = Q(1, 2**16), Q(1, 2**18), Q(123, 100)
    diagnosis = edab.dyadic_existence(c, a, p)
    assert diagnosis["feasible"] and diagnosis["K"] == 22
    report = edab.certify(c, a, d, declared_budget=p)
    assert report["required_budget"] == "319815/262144"
    assert edab.verify_certificate(c, a, d, report, declared_budget=p)

For cost minimization use edab.optimal_precision with positive rational weights and optional integer ceilings. For example, on examples/positive_margin.json the call with state step "1/16", budget "5/4" and default costs returns [4,5]. The capped solver enumerates the permitted box in cost order. It does not apply the unrestricted incumbent to this box. A computation limit can produce an inconclusive outcome. Never interpret that status as a feasible or infeasible certificate.

A finite result is a threshold. Compare it with the budget, or pass declared_budget to obtain an explicit admission flag. Pass an independently known budget to the replay routine when verifying that decision. The public solver records zero-based empty_rows. For compatibility the separate reference code uses a one-based empty_row for the first failure, and dyadic_existence uses one-based row numbers. Both L and H in public witness records are endpoint indices. Multiply by the endpoint step to recover physical values. The control grid uses fixed normalized input units.

The theorems assume diagonal input gains, rational data, aligned endpoints and a sound observation at actuation. The tests do not establish sensor validity, timing, processor arithmetic safety or hardware certification. ChatGPT assisted with derivations, text, programming and verification. The figure is generated from the numerical records.
