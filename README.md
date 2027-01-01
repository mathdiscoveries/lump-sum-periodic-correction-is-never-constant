# Periodic correction to the survival-normalized lump-sum win probability (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A price starts at `1` and is multiplied by `u` or `1/u` with equal probability at each step,
independently. One unit invested at date `0` is compared with `1/n` invested at each of the dates
`0, …, n-1`. Cash earns zero. The real number `u > 1` is fixed.

- `p_n` is the probability that the single investment ends strictly ahead.
- `b_n = 2^(1-n) binom(n-1, ⌊(n-1)/2⌋)`. For `n ≥ 1` this is the probability that the price stays at
  or above its start through date `n - 1`.

**Main result.** For every `u > 1` there is a continuous function `H` on the real line with period `1`,
not constant and not real-analytic on the whole line, such that

```text
p_n / b_n = log_u(n) + H(log_u(n)) + o(1)    as n → ∞ through all integers,
```

and `p_n / b_n - log_u(n)` has no limit. This is
`dca_correction_never_constant_never_analytic`. This theorem gives no error rate or quantitative
oscillation bound and leaves analyticity on smaller intervals open. The paper gives a separate
written bound for u ≥ 23/2, outside the 17 compared statements.

## Notation

`Y` is the Markov chain on `0, 1, 2, …` with `Y_0 = 0` that moves from `i` to `i + 1` with probability
`(i+2)/(2i+2)` and to `i - 1` with probability `i/(2i+2)`. `Y'` is an independent copy. Then

- `Z = ∑_t u^(-Y_t) + u⁻¹ ∑_t u^(-Y'_t)`, with sums over all `t ≥ 0`;
- `H_u(s) = E⌈s - log_u Z⌉ - s` for real `s`;
- `c_m` is the Fourier coefficient `∫_0^1 H_u(s) e^(-2πims) ds` for an integer `m`;
- `θ_m = 2πm / ln u`.

`α` and `β` are the two entire functions of `exists_unique_entire_solutions` below, and for `x > 0`

- `Per(x) = log_u x + β(x)/α(x) + ∑_(k≥0) 1/(α(u^k x) α(u^(k+1) x))`.

## Compared theorems

`comparator.json` lists 17 theorems. `Challenge.lean` states them with placeholders for the proofs.
The library proves the same statements under the same names, and `Solution.lean` imports it. No unproved result is assumed. The proofs use no `sorry`
and no `native_decide`, and their axioms are among `propext`, `Classical.choice` and `Quot.sound`.
`u > 1` is any real number.

1. `dca_correction_never_constant_never_analytic` (`Main.lean`): the main result above, with the
   survival probability in place of the binomial expression `b_n`.
2. `correction_regular` (`Correction.lean`): the expectation in `H_u(s)` exists for every real `s`,
   and `H_u` is bounded, continuous and has period `1`.
3. `harmonic_limsup` (`Main.lean`): `limsup |c_m|^(1/m) = 1` as `m → +∞`.
4. `harmonics_nonzero` (`Main.lean`): `c_m ≠ 0` for infinitely many positive integers `m`. `H_u` is
   not constant and not a trigonometric polynomial with period `1`. The fractional part of `log_u Z`
   is not uniformly distributed on `[0, 1)`.
5. `correction_not_analytic` (`Main.lean`): `H_u` is not real-analytic on the whole line.
6. `limit_points_eq_interval` (`Main.lean`): the limit points of `p_n / b_n - log_u(n)` form the set
   `H_u([0, 1])`, a compact interval of positive length. The sequence does not converge.
7. `no_analytic_periodic_function` (`Main.lean`): no real-analytic function `T` on the line with
   period `1` satisfies `p_n / b_n = log_u(n) + T(log_u(n)) + o(1)` as `n → ∞`.
8. `limitVar_facts` (`LimitVariable.lean`): almost surely both series in `Z` converge and `Z > 1`.
   `Z` is integrable with `E Z = 2u(u+1)/(u-1)²`, and `P(Z = x) = 0` for every real `x`.
9. `win_probability_expansion` (`Expansion.lean`): `p_n / b_n = log_u(n) + H_u(log_u(n)) + o(1)` as
   `n → ∞` through all integers.
10. `win_probability_asymptotic` (`Asymptotic.lean`): `p_n ~ √(2/π) log_u(n) / √n` as `n → ∞`.
11. `exists_unique_entire_solutions` (`Solutions.lean`): there is exactly one entire `α` with `α(0)
    = 1` and `α(uz) + α(z/u) = 2 e^z α(z)` for all complex `z`. For it there is exactly one entire
    `β` with `β(0) = 0` and `β(uz) + β(z/u) = 2 e^z β(z) - α(uz) + α(z/u)` for all complex `z`.
12. `wronskian_eq_one` (`Solutions.lean`): `α(uz) α(z) + β(uz) α(z) - β(z) α(uz) = 1` for all
    complex `z`.
13. `laplace_limitVar` (`Laplace.lean`): for `x ≥ 0`, `α(x)` and `α(ux)` are nonzero and `E e^(-xZ)
    = 1/(α(x) α(ux))`.
14. `per_mul_self` (`Per.lean`): for `x > 0` the series in `Per(x)` converges and `Per(ux) =
    Per(x)`.
15. `per_harmonics` (`Harmonics.lean`): for every nonzero integer `m`, `∫_0^1 Per(u^w) e^(-2πimw) dw
    = Γ(1 - iθ_m) c_(-m)` and `c_m = E[Z^(-iθ_m)] / (2πim)`.
16. `survProb_eq_centralWeight` (`Walk.lean`): for `n ≥ 1` the probability that the walk is
    nonnegative at the dates `0, …, n-1` equals `b_n`.
17. `chain_path_law` (`Chain.lean`): the constructed chain follows every finite path that starts at
    `0` with probability equal to the product of its transition probabilities.

The first 15 are the claims of the written result. The last two tie the definitions to their
description in words.

## Layout

Files are in `LumpSumPeriodicCorrectionNeverConstant/` unless another place is given.

- `Challenge.lean`, `Solution.lean`, `comparator.json` (top level): the statements, the import of the
  library that proves them, and the list of compared theorems.
- `Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Kernel.lean`, `Compare.lean`, `Walk.lean`: the walk killed at zero, its comparison with a stationary
  solution, and the link to counting sign sequences.
- `Chain.lean`, `LimitVariable.lean`, `Laplace.lean`: the chain `Y`, the variable `Z` and its Laplace
  transform.
- `CdfLimit.lean`, `Correction.lean`, `Expansion.lean`, `Asymptotic.lean`: the function `H_u` and the
  expansion.
- `Entire.lean`, `Solutions.lean`, `Per.lean`, `PerIntegral.lean`, `Harmonics.lean`: `α`, `β`, `Per` and
  the Fourier coefficients.
- `Growth.lean`, `Sector.lean`, `Extension.lean`, `AnalyticDecay.lean`, `Main.lean`: the argument
  against exponential decay of the coefficients, and the results on `H_u` and `p_n`.
- `Sanity.lean`: for each compared theorem, values that satisfy its hypotheses, and for each definition
  a test that holds and one that fails.
- `Verify.lean`: prints the axioms of the public theorems.
- `sources/` (top level): the written statement and proof, earlier work, and a description of the Lean
  proof in `sources/lean-proof.md`.

## Prior Work and Antecedents

The question is self-posed. These works are related, and none is assumed in Lean.

- Wei Xu, *Asymptotics for Exponential Functionals of Random Walks*,
  [arXiv:2201.02975](https://arxiv.org/abs/2201.02975). Theorem 2.7 treats fixed test functions with
  a Lipschitz condition away from zero. The written proof of the expansion
  (`win_probability_expansion`) adapts the decomposition at the minimum, a standard tool there, to a
  threshold that grows with `n`. Lean does not split the walk at its first minimum. It sums over the
  value of the minimum and writes the Laplace transform of the normalized sum on each such event as a
  difference of two expectations for the walk killed at zero (`avg_lowInd_exp`).
- Martine Babillot, Philippe Bougerol and Laure Elie, *The random difference equation X_n = A_n X_{n-1} + B_n in the critical case* (1997),
  [doi:10.1214/aop/1024404297](https://doi.org/10.1214/aop/1024404297). The existence of the invariant Radon measure is background, consulted through Theorem 2.1 of Buraczewski (arXiv:0710.3687). Neither proof assumes this result.
- Nina Gantert, Yuval Peres and Zhan Shi, *The infinite valley for a recurrent random walk in random environment*,
  [arXiv:0708.1739](https://arxiv.org/abs/0708.1739).
  Gantert, Peres and Shi credit Golosov for the almost sure finiteness of the conductance sum in
  (1.7). For independent fair potential increments of plus or minus `log u` with fixed real
  `u > 1`, this sum has the law of `Z`. This identification in law is given in prose. C8
  (`limitVar_facts`) independently proves finiteness in this special case by establishing almost
  sure convergence of both series defining `Z`.
- Sara Brofferio, Dariusz Buraczewski, Ewa Damek, *On the invariant measure of the random difference
  equation X_n = A_n X_{n-1} + B_n in the critical case*,
  [arXiv:0809.1864](https://arxiv.org/abs/0809.1864). Theorem 1.6 gives the limiting mass of the
  invariant measure over whole periods of the lattice.
- Dariusz Buraczewski, *On invariant measures of stochastic recursions in a critical case*,
  [arXiv:0710.3687](https://arxiv.org/abs/0710.3687). The spread-out condition on the multiplier law
  that fails for discrete products belongs to Theorem 2.2. Theorem 2.1 recalls the invariant-measure
  result of Babillot, Bougerol and Elie.
- Peter Kevei, *Implicit renewal theory in the arithmetic case*,
  [arXiv:1609.07339](https://arxiv.org/abs/1609.07339). Related tail asymptotics in the arithmetic
  case under moment conditions that do not hold here.
- Peter Kevei, *A note on the Kesten–Grincevičius–Goldie theorem*,
  [arXiv:1512.07262](https://arxiv.org/abs/1512.07262). Related tail asymptotics under moment
  conditions that do not hold here.
- Hayden Brown, *Dollar Cost Averaging Returns Estimation*,
  [arXiv:2112.09807](https://arxiv.org/abs/2112.09807). A log-normal lower bound for the returns of
  a regular investing schedule under geometric Brownian motion.
- Zeusu Sato, *A Clarifying Note on Long-Horizon Investment and Dollar-Cost Averaging: An Effective
  Investment Exposure Perspective*, [arXiv:2601.06074](https://arxiv.org/abs/2601.06074). Risk and
  uncertainty of investment schedules, compared by time-integrated invested capital.
- Zikun Ouyang, *Exponential functionals of two random walks and stationary measures of discrete
  growth processes*, [arXiv:2610.19673](https://arxiv.org/abs/2610.19673). Moments of exponential
  functionals for random walks with geometric or log-gamma increments.
- Konrad Kolesko, *Tail homogeneity of invariant measures of multidimensional stochastic recursions
  in a critical case*, [doi:10.1007/s00440-012-0437-0](https://doi.org/10.1007/s00440-012-0437-0).
  Invariant measures of multidimensional stochastic recursions in a critical case.
- Sara Brofferio, Dariusz Buraczewski, "On unbounded invariant measures of stochastic dynamical systems" ([arXiv:1304.7145](https://arxiv.org/abs/1304.7145)). Affine recursions and related systems in the critical case E log A = 0. Theorem 1.1 shows that the invariant Radon measure behaves like dx/x at infinity when the law of log A is aperiodic. The price steps here are u and 1/u, so log A lies on a lattice and that hypothesis fails.
- Reda Chhaibi, "A note on a Poissonian functional and a $q$-deformed Dufresne identity" ([arXiv:1406.5695](https://arxiv.org/abs/1406.5695)). Gives the law of the integral of q^(zeta_s) over s, for a simple continuous-time random walk zeta that drifts to infinity, through an inverse q-gamma variable. The sums in Z are exponential functionals of the same kind with q = 1/u, for the chain Y, whose step probabilities depend on its state.
- Nina Gantert, Achim Klenke, "The tail of the length of an excursion in a trap of random size" ([arXiv:2111.03028](https://arxiv.org/abs/2111.03028)). For a biased random walk in a trap of geometrically distributed size, Theorem 1.1 shows that the tail of the excursion length, multiplied by a power of t, approaches a nonconstant multiplicatively periodic function. The correction H(log_u(n)) here is an oscillation of the same kind, for a different quantity.

## Verification

```sh
lake build LumpSumPeriodicCorrectionNeverConstant Challenge Solution
lake env lean LumpSumPeriodicCorrectionNeverConstant/Verify.lean
```

Companion archive page: https://mathdiscoveries.org/results/lump-sum-periodic-correction-is-never-constant

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
