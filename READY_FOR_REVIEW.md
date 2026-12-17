# Review package

**Sharp zero counts for reciprocal and Pisot recurrences, and positivity at a radius collision**

Lluis Eriksson

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Scope and theorem mapping](STATEMENT_CONCORDANCE.md) · [Source checks](SOURCES.md) · [Lean audit](lean/audit.txt)

## Results to review

1. A local interpolation bound gives \(d-1\) and allows every prescribed set of that size in the indicated congruence class. A separate reciprocal construction of degree \(p-1\) attains \(p\) zeros for every prime \(p\ge5\).
2. The two infinite irreducible families in Section 4 have universal maximum five over nonzero rational seeds. The extremizers satisfy the exact valuation formula (2). Sections 5 and 5.1 distinguish a bound on the number of zeros from a search horizon.
3. Three two-parameter families have explicit positivity and first-negative criteria. At order four there is no eventually nonnegative phase for the specified oscillatory spectrum. Section 6.2 establishes the exact leading order and the two extreme additive errors for first failure above a collision.
4. The quotient-order classification gives 24 possible sets for quartics and 30 for quintics, including the empty set. In a height-two box with absolute trace at most one, resultant and companion-rank methods agree on 54 and 196 degenerate polynomials.
5. The three fixed examples have 6, 11 and 14 nonnegative zero indices. Running the classical quartic example backwards gives two extra indices. The shifted seed is \(0,-9,-24,-44\) and its full zero set is \(0,20,26,27,28,31,32,34,36,43,52\).

External review is needed for priority, possible earlier occurrences of the backward extension, and the mathematical arguments outside Lean. No unrestricted maximum in orders four or five, general decision result or independent reviewer rating is asserted. The biquadratic example concerns a biquadratic splitting field. An even quartic with nonzero constant would itself have an opposite pair of roots.

## Reproduction

Run from the package root. The recorded environment uses Python 3.12.3, pytest 9.2.0, Lean 4.36.0, pdfTeX from TeX Live 2023, Latin Modern and Poppler. The certificate generator uses the Python standard library.

~~~sh
sha256sum -c SHA256SUMS
python scripts/review.py
~~~

The driver checks the committed bytes, runs pytest with warnings as errors, cleans and builds Lean, verifies the dependency list, builds the paper with three passes in a temporary directory, and checks PDF metadata and extracted text. The PDF comparison is bytewise and can depend on the exact TeX distribution. The build timestamp is fixed for reproducibility. The final pass log is checked for warnings and box diagnostics.

For individual checks or intentional regeneration use the following commands. The generator without its check flag writes the JSON files and their manifest. The review driver with its write flag updates the PDF and Lean dependency extract.

~~~sh
python scripts/verify_zero_float.py --check
pytest -v -W error
(cd lean && lake clean && lake build --wfail)
python scripts/verify_zero_float.py
python scripts/review.py --write
~~~

## Recorded verification

| Layer | Result |
|---|---|
| Exact arithmetic | AST_AUDIT=(0,0,0). Five JSON certificates and a SHA-256 manifest reproduced |
| Tests | 78 passed with warnings treated as errors |
| Lean | Clean build passed. 29 audited theorems, no forbidden source tokens, dependency union contained in propext, Quot.sound and Classical.choice |
| Article | 18 A4 pages, 23 bibliography entries, correct author, clean final pass, no forbidden punctuation or workspace path in the source or extracted text |

The AST tuple counts floating-point or complex literals, true division operators and direct calls to the floating-point or complex constructors. Exact fractions are constructed explicitly. This source scan is a regression check. Mathematical correctness relies on the arguments and exact operations themselves.

The root checksums cover every distributed file except the checksum list itself. The archive excludes the original task brief, job logs, generated build caches and temporary TeX products.
