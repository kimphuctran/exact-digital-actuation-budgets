# Exact digital actuation budgets and minimum command precision for robust control

Kim Phuc Tran

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, 33 Xo Viet Nghe Tinh Street, Hoa Cuong Ward, Da Nang, Vietnam

## Reproducing the study

Run the following command from the root of S1 or the repository with Python 3.10 or later and a POSIX shell. The calculations use only the Python standard library. The numerical report records the interpreter used for the tests.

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

For cost minimization use edab.optimal_precision with positive rational weights and optional integer ceilings. For example, on examples/positive_margin.json the call with state step "1/16", budget "5/4" and default costs returns [4,5]. Under ceilings, the solver searches the permitted profiles in order of increasing cost. If the computation reaches its limit, the decision remains open.

A finite result is a threshold. Compare it with the budget, or pass declared_budget to obtain an explicit admission flag. Pass an independently known budget to the replay routine when verifying that decision. The public solver records zero-based empty_rows. The reference code numbers the first failing row (empty_row) from one, as does dyadic_existence. Both L and H in public witness records are endpoint indices. Multiply by the endpoint step to recover physical values. The control grid uses fixed normalized input units.

The model assumes diagonal input gains, rational data, aligned endpoints and a sound observation at actuation. The tests compare the computed commands and thresholds with direct enumeration. Figure 1 uses the exact values recorded in sweep.csv.


## Why 17 bits fail in the two-state model

For the observation with indices L = (−65536, −6553), H = (−52429, 0), multiply the second command interval by 65536. This gives [−58327.36, −58327.04]. A command at 16, 17 or 18 fractional bits must be a multiple of 1, 1/2 or 1/4 in these units. The first two grids miss the interval. The third contains −58327.25. For the uniform result, refinement.json records the count of 900 candidates examined at 18 bits and the resulting threshold 319815/262144.
