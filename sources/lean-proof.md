# The proof that Lean checks

`sources/proof.md` is the written proof. The Lean proof has the same two parts and the same final
contradiction. Part I uses another route: it does not cut the walk at its first minimum and does not
use loops. This file describes the Lean proof, and Section 7 lists every step of the written proof
with the theorem that proves or replaces it. All names are in the namespace
`LumpSumPeriodicCorrectionNeverConstant`. Throughout, `u > 1` is a real number and `r = 1/u`.

No published result is assumed. The theorems of analysis and probability used here are in Mathlib.

## 1. The walk killed at zero (`Kernel`, `Compare`, `Walk`)

Levels are shifted by one: the level `j ≥ 0` of the written proof is the state `j + 1` here, and the
walk is killed at `0`. `stay N` is `q(N)`.

1. The reflection principle gives the kernel of the killed walk as a difference of two values of the
   free kernel (`killKer`, `killStep_iterate_eq_sum`). The ballot identity `mul_freeKer_succ` gives
   `killKer m k i ≤ 2 k i q(m+1)/(m+1)` (`killKer_le`).
2. For a weight `w ≥ 0`, `damped w N k` is the expectation of `exp(-∑_{t=0}^{N} w(X_t))` on survival,
   for the walk started at `k`. A stationary solution `G` satisfies `2 G(k) = e^{-w(k)} (G(k+1) + G(k-1))`
   for `k ≥ 1`, together with `0 ≤ G(k) ≤ k`, `k - G(k) ≤ C₀` and convergence of
   `∑ i² (e^{w(i)} - 1)`. Then `|damped w N k / q(N) - G(k)| ≤ C k³/√(N+1)` for all `N` and `k`, with one
   constant `C` (`Stationary.damped_approx`). The upper bound compares `damped` with a supersolution.
   The lower bound inserts the upper bound into Duhamel's formula (`damped_duhamel`).
3. Let `v ≥ 0` with `∑ i² v(i)` finite, and let `g ≥ 0` satisfy `killStep g i + i v(i) = g(i)` for all
   `i ≥ 0`. Then the expectation of `∑_{t=0}^{N} v(X_t)` on survival, for the walk started at `k`, is at
   most `q(N) (g(k) + 40 k ∑ i² v(i) / √(N+1))` (`moment_le`). The proof writes this expectation as a
   convolution (`moment_eq_sum`) and bounds it by `potential_le` and `conv_potential_le`.
4. The minimum of the walk over the dates `0, …, N` is `-d` exactly when the walk started at `d + 1`
   survives and the walk started at `d` does not. So the Laplace transform of the normalized sum on
   this event is a difference of two damped expectations (`avg_lowInd_exp`), and the win probability
   is a sum over `d` (`winProbAt_eq`).

## 2. The limit variable (`Chain`, `LimitVariable`, `Laplace`)

1. Separating the first driving point gives one-step formulas for expectations along the chain started
   at any state `i` (`lintegral_step`, `integral_step`).
2. The function `i ↦ green u (i+1)/(i+1)` solves the one-step equation of the expected sum from the
   start `i` (`green_step`) and bounds that sum (`lintegral_sumE_le`), so the series converges almost
   surely. The difference of the two is constant in `i` and tends to `0` as `i → ∞`, so they are equal
   (`integral_pathSumFrom`). For `i = 0` the value is `2u²/(u-1)²`.
3. The sum has no atoms (`atom_eq_zero`). Let `s` be the supremum, over all starts and all real `x`, of
   the probability that the sum is `x`. From a state `i ≥ 1` the chain returns to `i` after two steps
   through `i + 1` or through `i - 1`, each with probability `1/4`, and the two ways add different
   amounts. After `n` rounds the probability at `x` is at most `4^{-n}` times a sum of `n + 1`
   probabilities at distinct points, plus `(1 - (n+1) 4^{-n}) s`. The first sum is at most `1`. For
   `(n+1) s ≥ 2` this gives `s ≤ s - 4^{-n}` if `s > 0`, a contradiction. The state `0` always moves to
   the state `1`.
4. For `x ≥ 0` the Laplace transform `E_i e^{-xA}` of the sum from the start `i` satisfies a linear
   one-step equation and tends to `1` as `i → ∞`. An explicit expression in `α` and `β` does the same.
   Two solutions of the equation are proportional, so they agree (`lapFrom_eq`). The case `i = 0` is
   `E e^{-xA(Y)} = 1/α(ux)`.
5. `G(k) = k E_{k-1} e^{-xA}` for `k ≥ 1`, with `G(0) = 0`, is a stationary solution for the weight
   `w(k) = x r^{k-1}` (`stationary`). The solutions at `x` and `x/u` satisfy
   `G_x(d+1) - G_{x/u}(d) = α(x r^d) E e^{-xZ}` (`lapSol_sub`).

## 3. The expansion (`CdfLimit`, `Correction`, `Expansion`, `Asymptotic`)

1. Let `d → ∞` with `(d+1)³/√(N+1) → 0`. For a natural number `m ≥ 0` take the expectation of
   `e^{-m S}` times the indicator that the minimum is `-d`, where `S` is the normalized sum. By Sections 1
   and 2 this expectation, divided by `q(N)`, tends to `E e^{-mZ}`. By the theorem of Weierstrass and the
   absence of atoms, the probability that the minimum is `-d` and `S < y`, divided by `q(N)`, tends to
   `P(Z < y₀)` if the thresholds `y` tend to a real number `y₀` (`tendsto_cdf`, `tendsto_lowProb`).
2. For `n = N + 1 ≥ 2`, put `k = 0` at the largest depth `d < log_u n` and count downwards. The
   difference of the two sides of the expansion is a series over `k ≥ 0` (`hasSum_termErr`), by the
   identity `∑_{k≥0} P(Z ≥ u^{θ+k}) = 1 - θ - H_u(θ)` for `0 < θ ≤ 1` (`tail_hasSum`).
3. For all `n ≥ 2` and `k ≥ 0`, the absolute value of the term at `k` is at most `C u^{-k}`, with one
   constant `C` (`termErr_bound`, from `moment_le` and Markov's inequality). Each term tends to `0`:
   otherwise some ultrafilter on `n` along which the phase `log_u n - ⌈log_u n⌉ + 1` converges would
   contradict step 1 (`tendsto_termErr`). Dominated convergence for series gives
   `win_probability_expansion`.
4. The product of Wallis gives `(N+1) q(N)² → 2/π` (`tendsto_stay_sq`), and with the boundedness of
   `H_u` this gives `win_probability_asymptotic`.

## 4. The entire functions and `Per` (`Entire`, `Solutions`, `Per`, `PerIntegral`, `Harmonics`)

1. The Taylor coefficients of `α` and `β` satisfy a recursion with divisor `u^n + u^{-n} - 2`, which tends to
   infinity. So for every `R > 0` the coefficients times `R^n` are bounded (`alphaCoeff_bound`,
   `betaCoeff_bound`), and both series converge on the whole plane. No continuation by the functional
   equation is needed.
2. A solution of the homogeneous equation that is entire and vanishes at `0` is zero
   (`homogeneous_eq_zero`). This gives uniqueness of both functions.
3. The Wronskian identity gives `Q(ux) = Q(x) + E e^{-xZ}` for `Q(x) = log_u x + β(x)/α(x)` and `x > 0`
   (`quo_mul`). `Per(x)` is the limit of `Q(u^K x)` as `K → ∞` (`tendsto_quo`), so `Per(ux) = Per(x)`.
4. For `x > 0` and an exponential variable `t` with mean `1`,
   `Per(x) = E[H_u(log_u t - log_u x) + log_u t]` (`perR_eq_integral`). Exchanging the integrals gives the
   Fourier coefficients with nonzero index (`per_harmonics`).

## 5. No exponential decay of the harmonics (`Growth`, `Sector`, `Extension`)

1. `|α|` and `|β|` are at most a constant times a power of `1 + |z|` on the closed left half plane
   (`growth_left`). On the whole plane there is an additional factor `e^{l(1+|z|)}` (`growth_univ`).
2. In the coordinate `s = log z` a sector is a horizontal strip. Let `π/2 < ω < π` and let `P` be
   continuous on `0 ≤ Im s ≤ ω`, analytic inside, invariant under `s ↦ s + ln u` and equal to `Per(e^s)`
   for real `s`. Put `psi(s) = (s/ln u) α(e^s) + β(e^s) - P(s) α(e^s)`, `γ = (ω - π/2)/2` and `κ = sin γ`.
   The theorem of Phragmén and Lindelöf in the strip is applied to
   `psi(s) e^s exp(e^{s - iγ})`. It gives `|psi(s)| ≤ C e^{-κ e^{Re s}}` for `Im s = π/2` and `Re s ≥ 0`
   (`psi_decay`). There `α(e^s)` grows at most like a power of `e^{Re s}`, so the Wronskian identity
   fails for large `Re s` (`no_extension`).
3. If `|Ĥ_u(m)| ≤ C q^m` for all `m ≥ 1`, with some `0 ≤ q < 1`, the gamma factor makes the Fourier
   series of `w ↦ Per(u^w)`, evaluated at `w = s/ln u`, converge to a function `P` of `s` as in step 2.
   So there is no such bound (`no_exp_decay`).

## 6. Consequences (`AnalyticDecay`, `Main`)

1. The Fourier coefficients of a real-analytic `1`-periodic function decay exponentially
   (`analytic_decay`). Lean bounds the `n`-th derivative by `C n! R^n` uniformly on the line and
   integrates by parts `n` times, with `n` proportional to `m`. The written proof shifts the contour of
   integration.
2. The density of `log_u n` modulo `1` comes from the integers `n_j = ⌈u^{s+j}⌉` (`exists_seq`).

## 7. The steps of the written proof

"Proved" means that the named theorems contain the step. "Replaced" means that Lean proves another
statement that serves the same purpose. The last column then says what Lean proves.

| Step in `proof.md` | Status | Lean |
|---|---|---|
| Plan | no step | It is an outline of the proof. |
| (1.1) law of the minimum | replaced | `minProb m l` is defined as `P(X_m = l) + P(X_m = l+1)`. `avg_lowInd`: this is the probability that the minimum over `m` steps is `-l`. `minProb_le`: it is at most `q(m)`. `minProb_zero` and `stay_eq_choose`: for `l = 0` it is `q(m) = 2^{-m} binom(m, ⌊m/2⌋)`. `le_minProb`: it is at least `q(m) (1 - (l+1)²/(m+1))`, which gives the limit of the ratio. The binomial form for `l ≥ 1` is not stated. |
| `q` is nonincreasing | proved | `stay_antitone` |
| (1.2) two bounds for `q(m)` | proved | `stay_le`, `le_stay` |
| (1.2) `q(m-1)/q(m) → 1` | replaced | `stay_succ_le` and `mul_stay_le`: `q(m+1) ≤ q(m)` and `(m+1) q(m) ≤ (m+2) q(m+1)`. These two bounds give the limit. |
| (1.3) staying nonnegative from `j` | replaced | `surv m k` belongs to the start `j = k - 1`. `surv_le`: `surv m k ≤ k q(m)`. `le_surv`: `surv m k ≥ q(m) (k - k³/(m+1))`, which gives the limit of the ratio. `surv_eq_sum`: it is the sum of `minProb m l` over `l < k`. |
| (1.4) the loop law | replaced | Loops are not used. The one-step formulas `lintegral_step` and `integral_step` for the chain take their place. |
| (1.5) `E B = 2u/(u-1)` | replaced | `integral_pathSumFrom` gives the expected sum along the chain from every start, without `B`. |
| Splitting at the first minimum, (2.0), (2.1) | replaced | `avg_lowInd_exp`: the expectation of `e^{-xS}` times the indicator that the minimum is `-d`, where `S` is the normalized sum, is `damped (lapWeight u x) N (d+1) - damped (lapWeight u (x/u)) N d`. `sum_eq_addSum`: on this event the original sum is `u^d` times the normalized sum. |
| (2.2) | replaced | `avg_lowInd` and `minProb_le` give `P(D = d) ≤ q(N)`. The sum over hitting times is not used. |
| (2.3) hitting time tail | replaced | `surv_le`. Here `P(T_d > m)` is `surv m d`, the probability that the walk from `d` is not killed. |
| (2.4) comparison of `R_d` with `G_{N,d}` | replaced | `lowProb_le` gives `R_d ≤ 1`. `tendsto_lowProb`: `R_d` tends to `P(Z < y₀)` along every filter on `N`, finer than `N → ∞`, for which `d → ∞`, `(d+1)³/√(N+1) → 0` and the threshold `(N+1) u^{-d}` tends to a real number `y₀`. For the full sequence `N → ∞`, `tendsto_termErr` states that for every fixed `k` the error of the term at the distance `k` below the largest admissible depth tends to `0`. `G_{N,d}` is not used. |
| (2.5) sum over the depth | proved | `winProbAt_eq`, for thresholds `x ≤ u^K` and the depths `d < K`. In `hasSum_termErr` it is used with `x = n ≥ 2` and `K = ⌈log_u n⌉`, so `d < K` means `d < log_u n`. |
| (3.1), (3.2) decomposition of `Y` at last exits, transience | replaced | The decomposition is not used. `ae_sumE_ne_top`: the series from every start converges almost surely, so each level is visited finitely often. `lapFrom_zero` gives the Laplace transform of `A(Y)`. |
| (3.3) `E A(Y)`, `E Z`, `Z > 1` | proved | `integral_pathSumFrom` at `i = 0`, `limitVar_facts`. The lower bound `1 + 1/u` is not stated. Lean proves `A ≥ 1` when the series converges (`one_le_pathSumFrom_zero`) and `Z > 1` almost surely. |
| (3.4) no atoms | proved | `measure_pathSumFrom_eq` for the sum from every start and `limitVar_facts` for `Z`. The proof is that of Section 2, step 3, without Sperner's theorem. |
| Properties of `H_u` | proved | `integrable_logVar`, `correction_bounds` (`-E log_u Z ≤ H_u ≤ 1 - E log_u Z`), `periodic_correction`, `continuous_correction`, `integral_correction` (the integral over `[0,1]` is `1/2 - E log_u Z`), `correction_regular` |
| (4.1) law of the conditioned walk | replaced | `killKer_le`: `killKer m k i ≤ 2 k i q(m+1)/(m+1)`. Lean does not condition the walk. |
| (4.2) expected sums | replaced | `moment_le`, with the conditions on `v` and `g` in Section 1, step 3: the first moment on survival is at most `q(N) (g(k) + 40 k ∑ i² v(i) / √(N+1))` for the start `k`. For fixed `k` this is at most `q(N)` times a constant. The proof uses `potential_le` and `conv_potential_le`. The separate bound `conv_small_le` is used for the lower bound of `damped` (`Stationary.le_damped`). |
| (4.3), (4.4) convergence of laws | replaced | `Stationary.damped_approx`, `lapSol_sub`, `tendsto_cdf` and `tendsto_lowProb`. For `d → ∞` with `(d+1)³/√(N+1) → 0`, the probability that the minimum is `-d` and the normalized sum is below `y`, divided by `q(N)`, tends to `P(Z < y₀)` if `y` tends to a real number `y₀`. The written step allows every `d → ∞` with `d q(N) → 0` and is uniform in the threshold. Lean states neither. |
| (5.1) counting formula for `log_u n + H_u(log_u n)` | replaced | `tail_hasSum` and `hasSum_termErr` |
| (5.2) and the two ranges of depths | replaced | `lowProb_lower`, `termErr_bound` and `tendsto_termErr`, then dominated convergence in `expansion_stay` |
| The expansion | proved | `win_probability_expansion` |
| `b_n ~ √(2/(πn))` and `p_n ~ √(2/π) log_u(n)/√n` | proved | `tendsto_sqrt_mul_centralWeight`, `win_probability_asymptotic` |
| (6.1), (6.2) the function `α` | proved | `isAlpha_alphaFn`, `isAlpha_unique`, `alphaCoeff_pos`. Lean proves uniqueness among entire functions and constructs the solution by the bound of Section 4, step 1. |
| (6.3) the function `β` | proved | `isBeta_betaFn`, `isBeta_unique`, with the same remark |
| `η` solves (6.1) | replaced | `psi_wronskian` with `P = 0` gives the Wronskian of `η` and `α` in the coordinate `s = log z`, directly from (6.4). The equation for `η` is not stated. |
| (6.4) the Wronskian | proved | `wronskian_eq_one` is the second form, for all complex `z`. `psi_wronskian` with `P = 0` is the first form in the coordinate `s = log z`. |
| (7.1) the two Laplace transforms | proved | `lapFrom_zero`, `integral_exp_limitVar`, `laplace_limitVar`. The recursion for loops is replaced by Section 2, step 4. |
| (7.2) `α(ux) ≥ e^x`, `Lap(x) ≤ e^{-x}` | proved | `exp_le_aR`, `lapZ_le_exp`, both for `x ≥ 0` |
| Convergence and continuity of `Per` | proved | `summable_lapZ` and `continuousOn_perR`, on `x > 0` |
| (8.1) and `Per(ux) = Per(x)` | proved | `quo_mul`, `perR_mul`, `per_mul_self` |
| (8.2) `Per` as an average | proved | `perR_eq_integral` |
| (8.3) the harmonics | proved | `per_harmonics`, with `harmonic_eq_moment` and `integral_sawtooth` |
| (8.4) decay of `psi` on the real axis | proved | `psi_real_bound`, for `x = e^σ ≥ 1` |
| (9.1) growth in a sector | replaced | `growth_univ` and `growth_left`, for `α` and `β` only and with other exponents. The bound for `psi` follows from them and from `strip_bound` inside `psi_decay`. |
| Section 10, limsup at most `1` | replaced | `limsup_le_one` uses that `\|Ĥ_u(m)\|` is bounded, not the bound `1/(2πm)`. |
| Step 1, `\|Γ(1-it)\|²` and its bound | replaced | `norm_sq_Gamma` is the identity, for `t ≠ 0`. `norm_Gamma_le`: `\|Γ(1-it)\| ≤ (1 + 2π\|t\|) e^{-π\|t\|/2}` for `t ≠ 0`. |
| Step 1, extension of `Per` | proved | `coeff_bound`, `perR_fourier_sum`, `exists_extension`, in the coordinate `s = log z` |
| Step 2, (10.1) | proved | `psi_wronskian` |
| Step 3, (10.2) | replaced | `psi_decay`: `\|psi\| ≤ C e^{-κy}` at `z = iy`, `y ≥ 1`, for some `κ > 0`. The auxiliary function is that of Section 5, step 2. |
| Step 4 and the limsup | proved | `no_extension`, `no_exp_decay`, `one_le_limsup`, `harmonic_limsup` |
| Consequence 1 | proved | `harmonics_nonzero` |
| Consequence 2 | proved | `analytic_decay`, `correction_not_analytic` |
| Consequence 3 | proved | `exists_seq`, `tendsto_along`, `limit_points_eq_interval` |
| Consequence 4 | proved | `eq_correction` (`T = H_u` for continuous `1`-periodic `T` with `p_n/b_n = log_u n + T(log_u n) + o(1)`), `no_analytic_periodic_function` |
| Remark 1, numerical values | not formalized | They illustrate the size of `Ĥ_u(1)`. No claim uses them. |
| Remark 2, coefficient bound | replaced | For nonzero indices the written proof obtains the endpoint rate `π/2` with a factor `1/√(abs m)` from (8.3), the bound `\|Ĥ_u(-m)\| ≤ 1/(2π\|m\|)` and the gamma estimate in Section 10, Step 1. Lean states neither that bound nor the endpoint rate. For bounded harmonics, `coeff_bound` with `a = 0` gives decay at each rate `b < π/2`. Its strict hypothesis excludes the endpoint. |
| Remark 2, analyticity and sector obstruction | proved | `analytic_perR_exp` gives real analyticity of `Per(e^s)` in `s`. By `no_extension`, for `π/2 < ω < π` there is no continuous extension to `0 ≤ arg z ≤ ω` that is analytic inside and invariant under `z ↦ uz`. |
| Remarks 3 and 4 | no step | They concern earlier work and numerical checks. |
