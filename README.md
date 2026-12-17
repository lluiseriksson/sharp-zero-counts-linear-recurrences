# Sharp zero counts for reciprocal and Pisot recurrences, and positivity at a radius collision

**Author:** Lluis Eriksson

[![CI](https://github.com/lluiseriksson/sharp-zero-counts-linear-recurrences/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/sharp-zero-counts-linear-recurrences/actions/workflows/ci.yml)

This repository contains the manuscript, exact arithmetic certificates, a Lean 4 formalization of the finite and witness level statements, and an adversarial test suite.

## Abstract

We give a reciprocal quartic and an irreducible Pisot quintic, each varying in an infinite family, for which the maximum number of zero indices over all nonzero rational initial vectors is exactly five. In the quintic proof a degree seven reduction has at most five roots in the residue field counted with multiplicity. For the extremizers we obtain the valuation at every index. A related construction in dimension p-1 attains p zeros. We also give exact first sign failures on three families, classify simultaneous orders of torsion quotients in degrees four and five, and certify six, eleven and fourteen zeros in three fixed examples. The eleven include two indices recovered by running a classical construction backwards.

## Contents

| Path | Description |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | Manuscript (18 A4 pages) |
| `STATEMENT_CONCORDANCE.md` | Mapping between paper statements, certificates, tests and Lean theorems, with the scope boundary |
| `SOURCES.md` | Checks against the cited literature |
| `certificates/` | Five JSON certificates and a SHA-256 manifest |
| `scripts/verify_zero_float.py` | Exact rational arithmetic generator and checker (standard library only) |
| `scripts/review.py` | Full local reproduction driver |
| `tests/test_adversarial.py` | Adversarial pytest suite |
| `lean/` | Lean 4.36.0 project (`Recurrences.lean`, `Families.lean`, `AuditAxioms.lean`, `audit.txt`) |

## Scope

The Lean development checks finite computations and witness level statements: 29 audited theorems, core `Init` imports only, no forbidden tokens, and axiom dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. The local counting rule, the cost estimates, the degree seven reduction and therefore the upper bounds on the maximal number of zeros rest on the written proofs in the manuscript and are not machine checked. See the Scope Boundary Ledger in the paper and `STATEMENT_CONCORDANCE.md`.

## Reproduction

Requirements: Python 3.12 with pytest, Lean 4.36.0 via elan, and optionally pdfTeX (TeX Live 2023) and Poppler for the paper check.

```sh
sha256sum -c SHA256SUMS
python scripts/verify_zero_float.py --check
pytest -v -W error
(cd lean && lake clean && lake build --wfail)
```

`python scripts/review.py` runs all of the above plus a three pass LaTeX rebuild with a bytewise PDF comparison, which can depend on the exact TeX distribution.

Continuous integration runs the checksum check, the exact certificate verifier, the test suite, a clean Lean build with warnings as errors, a comparison of the axiom report against `lean/audit.txt`, and a scan for forbidden Lean tokens.

## License

MIT. See `LICENSE`.
