# Statement concordance

All indices start at zero. The order of an individual sequence is minimal. The maximum in Theorems 1 and 2 ranges over every nonzero rational seed for the stated fixed monic polynomial. A table of zeros in Theorem 5 concerns its specified seed alone.

## Scope Boundary Ledger

| Paper | Proof in the article | Checked by Lean 4.36.0 | Exact computation |
|---|---|---|---|
| Theorem 1, pp. 3 to 5 | Newton interpolation, root division, degree bounds, construction in dimension \(p-1\), nondegeneracy and prescribed zero sets | The quartic witness used for \(p=5\) | Selected parameters at \(p=5,7,11,13,17\) in families.json |
| Theorem 2, pp. 5 and 6 | Irreducibility, embedding types, reduction and universal bound, exact valuation law | Both full infinite witness zero sets and the finite reduced polynomial bound | Independent 2401 cases, witness samples, valuations and shifted coefficients in families.json |
| Sections 5 and 5.1, pp. 7 and 8 | Norm estimate, large reciprocal subfamily, lift precision, arbitrary shifts and logarithmic growth | No general horizon proof | All sieve levels for three parameters of each row in families.json |
| Theorem 3, pp. 9 to 11 | Density, full sign diagrams, finite first-failure bounds, sharp delay asymptotics | Harmonic positivity equivalence for \(0<q\le1\), Gaussian norm and order four sign at index three | Exact rational first failures in phases.json |
| Theorem 4, pp. 12 to 14 | Galois restriction, translated supports, realizations, Mahler measure estimate and rank criterion | None | All spectra with polynomial witnesses, exponents and cofactors in spectra.json. The 1800-polynomial census in cone.json has an independent trace-rank test |
| Theorem 5, pp. 15 to 17 | Nondegeneracy, gaps and reverse extension, local exclusion by progression | Complete eleven-zero quartic equivalence, including all lifting steps | Exact finite certificates at orders three, four and five in records.json. Further backward samples are lower bounds only |

The manuscript proves the analytic implications used to interpret the integer computations. The executable verifier checks specified finite calculations. Parameter samples alone do not prove any universal assertion. The paper's restricted series, analytic root bounds, asymptotics and Galois theory have no Lean formalization here. No claim concerns unrestricted decidability or a largest possible number of zeros at order four or five.

## Audited declarations

Every theorem in the project is printed in [AuditAxioms.lean](lean/AuditAxioms.lean). The dependency extract is [audit.txt](lean/audit.txt). There are no external Lean libraries.

| Source and namespace | Theorem names | Mathematical use |
|---|---|---|
| [Recurrences.lean](lean/Recurrences.lean), Quartic | shift, stride, period | Section 9. Companion row, exact difference at 138 and period modulo 139 for any integral solution of the fixed recurrence |
| Quartic | scaledLaw, taylor | Section 9. The integral divided difference satisfies the quartic recurrence. Two summations give a remainder divisible by \(139^2\) after removing the scale |
| Quartic | lift139, noReturn | Section 9. Multiply the stride and scale by 139 and preserve the slope residue. Strong induction on the return gap excludes equality at any positive gap when the slope is a unit |
| Quartic | recurrence, table, exactZeros | Sections 8.1 and 9. The seed \(0,-9,-24,-44\), all 138 residue tests, unit inverses and the exact zero set for every natural index |
| [Families.lean](lean/Families.lean), Families | salemLaw, salemStart, salemTail, salemZeros | Section 4. Direct integer recurrence proof for every \(a\ge3\), including the arithmetic progression in Theorem 2 |
| Families | pisotLaw, pisotStart, pisotRelation | Section 4. The Lean variable \(t\) equals \(e\) in the paper. Taking \(t=5(36+49k)\) gives \(5a=t^2\) |
| Families | pisotGrowth, pisotTail, pisotZeros | Section 4.1. The invariant interval argument and the zero set for every integral \(t\ge180,\ 5a=t^2\) |
| Seven | ceiling, attained | Equation (4). The score is at most five for each of the 343 depressed quartics and equals five at \((1,0,1)\) |
| Families | normStep, gaussNorm, square, chebyshev, harmonicBound | Section 6.1. Integer Gaussian norm and the square identity giving the lower bound |
| Families | fourthSign | Section 6. With \(q=Q/R,\ b=B/D\), use the arguments \(Q,B,R^3\) when \(D=1\). For general denominators take \(q=Q'/R'\) with \(D\) dividing \(R'\), then use \(Q',B,(R')^3/D\). The resulting integer has the sign of \(V_3\) |
| Families | harmonicIff | Section 6.1. With \(a=A/D,\ q=u/v\), the Lean term equals \(Dv^n5^{2n}H_n\). Its nonnegativity for all \(n\) is equivalent to \(35D\le A\) and \(43Du\le Av\) |

## Certificate conventions

* A polynomial list starts with its constant term. Recurrence seeds run forward. The companion matrix acts on a column with the oldest entry first.
* The exponent of the first cyclotomic polynomial records equal-root pairs, including repeated roots. The spectrum omits order one.
* The residual cofactor is the exact quotient after removing every listed cyclotomic power. Integer arithmetic suffices to reconstruct each resultant.
* A null first failure in phases.json means all terms are nonnegative for that parameter. A nonnegative index is the first strict negative.
* The valuation samples omit zeros and unit values. The proof of the complete formula is in Sections 3 and 4.
