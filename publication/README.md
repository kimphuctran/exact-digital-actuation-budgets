# Exact digital actuation budgets and minimum command precision for robust control

Kim Phuc Tran · R4

[Read the paper](dist/EDAB_Automatica_R4_Manuscript.pdf) · [Download all public files](dist/EDAB_Automatica_R4_Package.zip) · [File checksums](dist/EDAB_Automatica_R4_SHA256SUMS.txt)

## Contents

| File | Contents |
| --- | --- |
| [Source](dist/EDAB_Automatica_R4_Source.zip) | Two-column article in LaTeX with the vector figure. Extract both files in one directory and run pdflatex on EDAB_Manuscript.tex three times. |
| [S1](dist/EDAB_Automatica_R4_S1.zip) | Python code, instances, exact results, figure, numerical report and tests. The instructions are in reproduction/README.md. |
| [S2](dist/EDAB_Automatica_R4_S2.zip) | Lean 4 sources, versions, checker, dependency report and a guide to each mathematical result. The instructions are in README.md. |

The full archive also contains the separate figure, its caption, article metadata and a checksum list. To check a download of the entire dist directory, run the following command inside it.

    sha256sum -c EDAB_Automatica_R4_SHA256SUMS.txt

## Results

The baseline problem at observation step 2⁻¹⁶ has no feasible common command precision of 17 fractional bits. At 18 bits the required budget is 319815/262144, below 123/100. The [numerical report](Numerical_report.txt) records this comparison and the independent enumeration checks.

The [proof guide](../formal/README.md) connects the paper to the eight Lean modules. The [dependency report](Lean_report.txt) lists all 135 public theorem declarations, including the helper lemmas. Each axiom list comes from Lean. The check covers the formal statements in those modules. S1 tests the numerical implementation separately.

[Source revision](https://github.com/kimphuctran/exact-digital-actuation-budgets/tree/48e25a37a31d354d3ca67ceb58c20645dd33f2cd) · [Lean run](https://github.com/kimphuctran/exact-digital-actuation-budgets/actions/runs/53049196803) · [Numerical run](https://github.com/kimphuctran/exact-digital-actuation-budgets/actions/runs/53049196752)

## Rebuild the public package

From the repository root, use a Python 3 environment with Matplotlib, TeX Live with the packages listed in EDAB_Manuscript.tex, Git and GNU coreutils.

    sha256sum --quiet -c reproduction/SHA256SUMS
    python3 reproduction/plot.py
    cp figures/Figure_1.pdf publication/
    (cd publication && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error EDAB_Manuscript.tex || exit 1; done)
    python3 publication/package.py

The packaging script checks the statement count and the Git blob IDs of all S2 source files against the recorded Lean run. It verifies all four ZIP files, extracts both supplements, checks their hashes and runs the Python unit tests from the extracted S1 directory. PDF bytes can vary across TeX and Matplotlib versions.
