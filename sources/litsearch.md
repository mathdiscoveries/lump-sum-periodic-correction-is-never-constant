# Prior work

The question: a price is multiplied by `u` or `1/u` with equal odds at each step. After division by
the probability that the price stays at or above its start, how does the probability that a lump sum
beats equal instalments behave as the number of dates grows? Is the periodic correction to `log_u n`
constant or real-analytic?

The search was run on 2026-12-23, with arXiv, DataCite, OEIS, Hexagon and open web search. It found no
statement of the expansion or of the behaviour of the correction. Google Scholar and CORE were not
available, and paywalled full texts, printed monographs and unindexed notes were not searched in full.

## Nearest works

- **Xu, "Asymptotics for Exponential Functionals of Random Walks"** (arXiv:2201.02975). Theorem 2.7
  treats fixed test functions with a Lipschitz condition away from zero. Here the test is the
  indicator of a threshold that grows with `n`. The written proof adapts the decomposition at the
  minimum, a standard tool there, to this threshold.
- **Brofferio, Buraczewski and Damek, "On the invariant measure of the random difference equation
  X_n = A_n X_{n-1} + B_n in the critical case"** (arXiv:0809.1864). Theorem 1.6 gives the limiting
  mass of the invariant measure over whole periods of the lattice. It leaves the phase inside a
  period undetermined and does not treat a finite-time probability with a growing threshold.
- **Buraczewski, "On invariant measures of stochastic recursions in a critical case"**
  (arXiv:0710.3687). Theorem 2.2 requires the multiplier law to be spread out, which fails here.
  The invariant-measure existence result recalled in Theorem 2.1 has no such requirement.
- **Kevei, "Implicit renewal theory in the arithmetic case"** (arXiv:1609.07339) and **"A note on the
  Kesten–Grincevičius–Goldie theorem"** (arXiv:1512.07262). They need `E A^κ = 1` for some `κ > 0`, or
  related moment regimes. Here `E A^κ > 1` for every `κ > 0`.
- **"The random difference equation X_n = A_n X_{n-1} + B_n in the critical case"**
  (https://www.researchgate.net/publication/267975984_The_random_difference_equation_X_n_A_n_X_n-1_B_n_in_the_critical_case).
  Existence and uniqueness of a Radon invariant measure and a limit theorem for occupation times.
- **"Tail homogeneity of invariant measures of multidimensional stochastic recursions in a critical
  case"** (https://link.springer.com/article/10.1007/s00440-012-0437-0) and **"On the affine recursion
  on R_+^d in the critical case"** (https://alea.impa.br/articles/v18/18-37.pdf). The second assumes
  dimension at least two.
- **"Exponential functionals of two random walks and stationary measures of discrete growth
  processes"** (arXiv:2610.19673). Random walks with geometric or log-gamma increments.
- **Brown, "Dollar Cost Averaging Returns Estimation"** (arXiv:2112.09807). A log-normal lower bound
  for the returns of a regular investing schedule under geometric Brownian motion.
- **"A Clarifying Note on Long-Horizon Investment and Dollar-Cost Averaging: An Effective Investment
  Exposure Perspective"** (arXiv:2601.06074), **"Dollar Cost Averaging vs Optimal Buy-and-Hold in a
  Model with Equity Momentum, Reversion, and Mispricing"**
  (https://finance.business.uconn.edu/wp-content/uploads/sites/723/2022/08/DCAAugust2022.pdf) and
  **"Dollar Cost Averaging vs Lump Sum: Evidence from Investing Simulations on Real Data"**
  (https://www.informs-sim.org/wsc14papers/includes/files/086.pdf). Exposure, preferences and
  simulations.
