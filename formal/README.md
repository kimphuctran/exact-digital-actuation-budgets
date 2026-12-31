# EDAB — Supplement S2

Exact digital actuation budgets and minimum command precision for robust control  
Kim Phuc Tran

## Reproduce the check

Install elan and Python 3. In the directory containing lean-toolchain and lakefile.toml, run

    lake update
    lake exe cache get
    bash check.sh

Lean and mathlib use v4.19.0. The GitHub Actions run also archives the resolved lake-manifest.json. The script runs Lean on each file and checks the dependency reports from every public theorem. The permitted axioms are propext, Classical.choice and Quot.sound. A report with fewer dependencies also passes. See audit.py for the exact checks. The archived text report identifies the revision and the successful run.

## Reading the statements

Each line below refers to declarations under EDAB followed by the file stem. The row calculations use real intervals and integer ticks. The cell calculations use rational affine coefficients and integer indices. Clearing scales and choosing signs connect the scalar magnitude inequalities to the signed command grid. The files give modular proofs. Applying them to a particular system requires instantiating the data and hypotheses at each stage. The numerical solver, the enumeration experiments, processor arithmetic and physical actuators lie outside the Lean development.

| R4 result | File | Main declarations and hypotheses |
| --- | --- | --- |
| Lemma 1 | Row | robust_row and robust_ticks use the two exact scalar extrema and independent off-diagonal endpoints. nearest_tick, minimum_cost, unique_minimum and integer_admission handle the budget with positive weights. |
| Lemma 2 | Row | extend_box and maximal_suffices enlarge each admissible interval within its integer domain. |
| Lemma 3 | Vertices | round_translate moves a rounded affine value by integral increments. period_clears obtains the increments from the least common multiple of slope denominators. |
| Theorem 4 | Affine, Vertices | lower_affine, upper_affine and cell_cast represent the row endpoints on a fixed sign cell. Use ticks, integer caps and the weight per tick. band_test, controller_iff and all_cells_iff test admission at an arbitrary budget. sign_cells_card and total_candidates_card bound the number of tests. Varying the budget identifies its infimum. |
| Corollary 5 | Row | coverage_box supplies a containing box. geometric_feedback and feedback_limsup use the scalar comparison recurrence with a strict contraction. |
| Example 6 | Examples | example6 checks four admissible observations and the missing interior tick. |
| Proposition 7 | Cutoff | prop7, prop7_rounding and prop7_fine compare minima on the finite nonempty family of observations as the steps shrink. |
| Proposition 8 | Cutoff | prop8 and prop8_nested use inclusion of command grids under coordinatewise refinement. |
| Theorem 9 | Scales, Cutoff | row_dvd, row_pos, affine, magnitude_scales and budget_scale clear the denominators. forced_grid, finite_cutoff, theorem9_from_denominators and theorem9 use a common scale and a bound on the weighted rounding error. signed_fits and signed_atSteps restore signed representatives. |
| Example 10 | Examples | example10 and noThird show why the forced third cannot be dyadic. |
| Theorem 11 | Faces | Translate the cell to integer indices from zero to the extent on each axis. row_pair, active_cost and capped_condition express equality by affine pieces. face_iff and theorem11 extend the dyadic test from the corners and their axial neighbours. total_count bounds the samples. |
| Example 12 | Examples | example12_singleton and example12 check the forced affine values and the non-dyadic interior value. |
| Corollary 13 | Cutoff | approximate, no_dyadic_singleton and corollary13 give the greatest lower bound and the obstruction at a singleton. |
| Proposition 14 | Precision | capped_iff uses upward closure. cost_bound and optimum require positive bit prices and a feasible seed. In the capped problem the feasible set includes the ceilings. |
| Example 15 | Examples | example15_unique and example15_cost check the feasible capped profile and a cheaper uncapped choice. half_step_erosion checks the separate rounding example. |

The full dependency report lists helper lemmas as well as the displayed results. S1 provides the independent computational experiments.
