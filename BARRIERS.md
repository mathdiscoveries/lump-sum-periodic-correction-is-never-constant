# Barriers

**None. All 17 compared theorems are proved, and no unproved result is assumed.**

The compared theorems are the 17 names in `comparator.json`. Their proofs in the library use no `sorry`
and no `native_decide`. Their axioms are among `propext`, `Classical.choice` and `Quot.sound`.
`Challenge.lean` holds the statements only, with placeholders for the proofs.

## Prior work and antecedents

For C9 the written proof adapts the decomposition at the minimum used by Wei Xu,
*Asymptotics for Exponential Functionals of Random Walks*
([arXiv:2201.02975](https://arxiv.org/abs/2201.02975)), to a growing threshold.
The Lean proof instead sums over the depth and uses transforms of the killed
walk. It invokes no external theorem from these papers.

- Martine Babillot, Philippe Bougerol and Laure Elie, *The random difference equation X_n = A_n X_{n-1} + B_n in the critical case* (1997),
  [doi:10.1214/aop/1024404297](https://doi.org/10.1214/aop/1024404297). The existence of the invariant Radon measure is background, consulted through Theorem 2.1 of Buraczewski (arXiv:0710.3687). Neither proof assumes this result.
- Nina Gantert, Yuval Peres and Zhan Shi, *The infinite valley for a recurrent random walk in random environment*,
  [arXiv:0708.1739](https://arxiv.org/abs/0708.1739).
  Gantert, Peres and Shi credit Golosov for the almost sure finiteness of the conductance sum in
  (1.7). For independent fair potential increments of plus or minus `log u` with fixed real
  `u > 1`, this sum has the law of `Z`. This identification in law is given in prose. C8
  (`limitVar_facts`) independently proves finiteness in this special case by establishing almost
  sure convergence of both series defining `Z`.
- Sara Brofferio, Dariusz Buraczewski and Ewa Damek,
  [arXiv:0809.1864](https://arxiv.org/abs/0809.1864). For the recursion here with positive offsets,
  Step 1 of the proof of Proposition 2.8 gives support on the positive half-line. Theorem 1.6 gives
  the limiting mass of the invariant measure over whole periods of the lattice. This limit leaves
  variation within a period undetermined.

## What the theorems do not say

- There is no rate for the error term in the expansion and no lower bound for the length of the
  interval `H_u([0, 1])`.
- Infinitely many Fourier coefficients of `H_u` with positive index are nonzero. No particular one is
  shown to be nonzero.
- `H_u` is not real-analytic on the whole line. Analyticity on a smaller interval is left open.
- The factor `u > 1` is fixed while `n → ∞`, the steps are fair and independent, and cash earns zero.

## Not formalized

Remark 1 of `sources/proof.md` gives illustrative first-harmonic magnitudes at `u = 2` and `u = 1.5`.
The paper’s separate two-phase calculation for `u ≥ 23/2`, including the gap bound for `u ≥ 16` and
both signs at `u = 16`, also lies outside the 17 Lean comparisons. None of the compared statements
depends on these estimates.
