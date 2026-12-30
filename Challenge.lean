/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProductMeasure

/-!
# The periodic correction to the lump-sum win probability: statements

An asset starts at price `1` and its price is multiplied by `u` or `1/u` at each step, with equal
probability and independently. One unit invested at date `0` is compared with `1/n` invested at each
of the dates `0, …, n-1`. For a fixed real `u > 1`, `p_n` is the probability that the single
investment ends strictly ahead, and `b_n` is the probability that the price stays at or above its
start through date `n - 1`.

As `n → ∞`, `p_n / b_n - log_u n` follows a continuous `1`-periodic function `H_u` of `log_u n`. The
theorems below state this expansion, that `H_u` is never constant and never real-analytic on the
line, and an explicit form of its Fourier coefficients.

The definitions come first and the theorems follow. The proofs here are placeholders.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology
open scoped Real

/-! ## 1. The price walk and the win probability -/

/-- The simple walk driven by the signs `ω`: the number of `true` minus the number of `false` among
the first `t` signs. -/
def walk {N : ℕ} (ω : Fin N → Bool) (t : ℕ) : ℤ :=
  ∑ i : Fin N, if (i : ℕ) < t then (if ω i then 1 else -1) else 0

/-- The probability that `∑_{t=0}^{n-1} u^{-X_t} < x` for the simple symmetric walk `X`, computed as
the proportion of the `2^(n-1)` equally likely sign sequences of length `n - 1`. The price at date
`t` is `u^{X_t}` and cash earns zero, so `winProbAt u n n` is the probability `p_n` that one unit
invested at date `0` ends strictly ahead of `1/n` invested at each of the dates `0, …, n-1`. -/
noncomputable def winProbAt (u x : ℝ) (n : ℕ) : ℝ :=
  (Nat.card {ω : Fin (n - 1) → Bool // ∑ t ∈ Finset.range n, u ^ (-(walk ω t)) < x} : ℝ) /
    2 ^ (n - 1)

/-- The probability that the simple symmetric walk is nonnegative at all dates `0, …, n-1`. For
`u > 1` this means that the price stays at or above its start through date `n - 1`. -/
noncomputable def survProb (n : ℕ) : ℝ :=
  (Nat.card {ω : Fin (n - 1) → Bool // ∀ t ∈ Finset.range n, 0 ≤ walk ω t} : ℝ) / 2 ^ (n - 1)

/-- The number `b_n = 2^(1-n) * binom(n-1, ⌊(n-1)/2⌋)`, for `n ≥ 1`. -/
noncomputable def centralWeight (n : ℕ) : ℝ :=
  ((n - 1).choose ((n - 1) / 2) : ℝ) / 2 ^ (n - 1)

/-! ## 2. The chain `Y`, the variable `Z` and the correction `H_u` -/

/-- The transition probabilities of the chain `Y` on `0, 1, 2, …`: from `i` to `i + 1` with
probability `(i+2)/(2i+2)` and from `i` to `i - 1` with probability `i/(2i+2)`. -/
noncomputable def stepProb (i j : ℕ) : ℝ :=
  if j = i + 1 then ((i : ℝ) + 2) / (2 * i + 2) else if j + 1 = i then (i : ℝ) / (2 * i + 2) else 0

/-- The law of an infinite sequence of independent uniform points of `[0, 1]`. -/
noncomputable def driveLaw : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

/-- The chain `Y`, started at `0` and driven by uniform points: at time `t`, from the state `i`, it
moves up if the point `ω t` is at most `(i+2)/(2i+2)` and down otherwise. From `0` it always moves
up. `chain_path_law` states that under `driveLaw` this is the Markov chain with transition
probabilities `stepProb`. -/
noncomputable def chain (ω : ℕ → unitInterval) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if (ω t : ℝ) ≤ ((chain ω t : ℝ) + 2) / (2 * (chain ω t : ℝ) + 2) then chain ω t + 1
    else chain ω t - 1

/-- The sum `A(Y) = ∑_{t ≥ 0} u^{-Y_t}`. As usual for a real `tsum`, the value is `0` when the series
diverges. For `u > 1`, `limitVar_facts` states that this has probability zero. -/
noncomputable def pathSum (u : ℝ) (ω : ℕ → unitInterval) : ℝ :=
  ∑' t : ℕ, u ^ (-(chain ω t : ℤ))

/-- The law of two independent driving sequences, one for `Y` and one for its copy `Y'`. -/
noncomputable def pairLaw : Measure ((ℕ → unitInterval) × (ℕ → unitInterval)) :=
  driveLaw.prod driveLaw

/-- The variable `Z = A(Y) + u⁻¹ A(Y')`, where `Y'` is an independent copy of `Y`. -/
noncomputable def limitVar (u : ℝ) (p : (ℕ → unitInterval) × (ℕ → unitInterval)) : ℝ :=
  pathSum u p.1 + u⁻¹ * pathSum u p.2

/-- The correction `H_u(s) = E[⌈s - log_u Z⌉] - s`, where `⌈x⌉` is the least integer `≥ x`. -/
noncomputable def correction (u s : ℝ) : ℝ :=
  (∫ p, (⌈s - Real.logb u (limitVar u p)⌉ : ℝ) ∂pairLaw) - s

/-- The Fourier coefficient `∫_0^1 H_u(s) e^{-2πims} ds` of the correction, for an integer `m`. -/
noncomputable def harmonic (u : ℝ) (m : ℤ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (correction u s : ℂ) * Complex.exp (-(2 * π * Complex.I * m * s))

/-! ## 3. The two entire functions and the function `Per` -/

/-- `α` is entire, `α(0) = 1`, and `α(uz) + α(z/u) = 2 e^z α(z)` for all complex `z`. -/
structure IsAlpha (u : ℝ) (α : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ α
  zero : α 0 = 1
  eqn : ∀ z : ℂ, α (u * z) + α (z / u) = 2 * Complex.exp z * α z

/-- `β` is entire, `β(0) = 0`, and `β(uz) + β(z/u) = 2 e^z β(z) - α(uz) + α(z/u)` for all complex
`z`. -/
structure IsBeta (u : ℝ) (α β : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ β
  zero : β 0 = 0
  eqn : ∀ z : ℂ, β (u * z) + β (z / u) = 2 * Complex.exp z * β z - α (u * z) + α (z / u)

/-- The function `Per(x) = log_u x + β(x)/α(x) + ∑_{k ≥ 0} 1/(α(u^k x) α(u^{k+1} x))`, for real
`x > 0`. -/
noncomputable def per (u : ℝ) (α β : ℂ → ℂ) (x : ℝ) : ℂ :=
  (Real.logb u x : ℂ) + β x / α x + ∑' k : ℕ, 1 / (α (u ^ k * x) * α (u ^ (k + 1) * x))

/-- The frequency `θ_m = 2πm / ln u`. -/
noncomputable def theta (u : ℝ) (m : ℤ) : ℝ := 2 * π * m / Real.log u

/-! ## 4. The main result -/

/-- **Main result.** For every real `u > 1`, the win probability divided by the survival
probability, minus `log_u n`, follows a continuous `1`-periodic function `H` of `log_u n` up to an
error that tends to `0` as `n → ∞` through all integers. This `H` is not constant and not
real-analytic on the whole line, and the sequence itself has no limit.

The proof in the library takes `H = correction u`. For this function see `correction_regular`,
`harmonics_nonzero`, `correction_not_analytic`, `win_probability_expansion` and
`limit_points_eq_interval`. The last two have `centralWeight n` in place of `survProb n`, and
`survProb_eq_centralWeight` says that the two are equal for `n ≥ 1`. -/
theorem dca_correction_never_constant_never_analytic (u : ℝ) (hu : 1 < u) :
    ∃ H : ℝ → ℝ, Continuous H ∧ Function.Periodic H 1 ∧
      (¬ ∃ c : ℝ, ∀ s, H s = c) ∧
      ¬ AnalyticOnNhd ℝ H Set.univ ∧
      Tendsto (fun n : ℕ => winProbAt u n n / survProb n - Real.logb u n
        - H (Real.logb u n)) atTop (𝓝 0) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => winProbAt u n n / survProb n
        - Real.logb u n) atTop (𝓝 L) := by
  sorry

/-! ## 5. Theorem A: the periodic correction -/

/-- For `u > 1` the expectation that defines `H_u(s)` exists for every real `s`, and `H_u` is a
bounded continuous `1`-periodic function. -/
theorem correction_regular (u : ℝ) (hu : 1 < u) :
    (∀ s : ℝ, Integrable (fun p => (⌈s - Real.logb u (limitVar u p)⌉ : ℝ)) pairLaw) ∧
      (∃ C : ℝ, ∀ s : ℝ, |correction u s| ≤ C) ∧
      Continuous (correction u) ∧ Function.Periodic (correction u) 1 := by
  sorry

/-- For every `u > 1`, `limsup_{m → +∞} |Ĥ_u(m)|^{1/m} = 1`. The limsup is taken in `[0, ∞]`. -/
theorem harmonic_limsup (u : ℝ) (hu : 1 < u) :
    limsup (fun m : ℕ => ‖harmonic u m‖ₑ ^ (1 / (m : ℝ))) atTop = 1 := by
  sorry

/-- For every `u > 1`, the Fourier coefficient `Ĥ_u(m)` is nonzero for infinitely many positive
integers `m`, `H_u` is not constant and not a trigonometric polynomial, and the fractional part of
`log_u Z` is not uniformly distributed on `[0, 1)`. -/
theorem harmonics_nonzero (u : ℝ) (hu : 1 < u) :
    {m : ℕ | 0 < m ∧ harmonic u m ≠ 0}.Infinite ∧
      (¬ ∃ c : ℝ, ∀ s : ℝ, correction u s = c) ∧
      (¬ ∃ (N : ℕ) (c : ℤ → ℂ), ∀ s : ℝ, (correction u s : ℂ) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (2 * π * Complex.I * k * s)) ∧
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1,
        pairLaw {p | Int.fract (Real.logb u (limitVar u p)) ≤ t} = ENNReal.ofReal t := by
  sorry

/-- For every `u > 1`, `H_u` is not a real-analytic function on the real line: there is a real point
at which it is not analytic. -/
theorem correction_not_analytic (u : ℝ) (hu : 1 < u) :
    ¬ AnalyticOnNhd ℝ (correction u) Set.univ := by
  sorry

/-- For every `u > 1`, the set of limit points of the sequence `p_n / b_n - log_u n` is
`H_u([0, 1])`. This set is a compact interval of positive length, and the sequence does not
converge. -/
theorem limit_points_eq_interval (u : ℝ) (hu : 1 < u) :
    {x : ℝ | MapClusterPt x atTop
        (fun n : ℕ => winProbAt u n n / centralWeight n - Real.logb u n)} =
        correction u '' Set.Icc 0 1 ∧
      (∃ a b : ℝ, a < b ∧ correction u '' Set.Icc 0 1 = Set.Icc a b) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n - Real.logb u n)
        atTop (𝓝 L) := by
  sorry

/-- For every `u > 1`, no real-analytic `1`-periodic function `T`, and in particular no constant,
satisfies `p_n / b_n = log_u n + T(log_u n) + o(1)` as `n → ∞` through the integers. -/
theorem no_analytic_periodic_function (u : ℝ) (hu : 1 < u) :
    ¬ ∃ T : ℝ → ℝ, AnalyticOnNhd ℝ T Set.univ ∧ Function.Periodic T 1 ∧
      Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n - Real.logb u n
        - T (Real.logb u n)) atTop (𝓝 0) := by
  sorry

/-! ## 6. Theorem B: the expansion -/

/-- For `u > 1`, almost surely both series in `Z` converge and `Z > 1`. Moreover `Z` is integrable
with `E Z = 2u(u+1)/(u-1)²`, and `P(Z = x) = 0` for every real `x`. -/
theorem limitVar_facts (u : ℝ) (hu : 1 < u) :
    (∀ᵐ p ∂pairLaw, Summable (fun t : ℕ => u ^ (-(chain p.1 t : ℤ))) ∧
        Summable (fun t : ℕ => u ^ (-(chain p.2 t : ℤ))) ∧ 1 < limitVar u p) ∧
      Integrable (limitVar u) pairLaw ∧
      ∫ p, limitVar u p ∂pairLaw = 2 * u * (u + 1) / (u - 1) ^ 2 ∧
      ∀ x : ℝ, pairLaw {p | limitVar u p = x} = 0 := by
  sorry

/-- For `u > 1`, `p_n / b_n = log_u n + H_u(log_u n) + o(1)` as `n → ∞` through all integers. -/
theorem win_probability_expansion (u : ℝ) (hu : 1 < u) :
    Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n
      - (Real.logb u n + correction u (Real.logb u n))) atTop (𝓝 0) := by
  sorry

/-- For `u > 1`, `p_n ~ √(2/π) log_u(n) / √n` as `n → ∞`. -/
theorem win_probability_asymptotic (u : ℝ) (hu : 1 < u) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => winProbAt u n n)
      (fun n : ℕ => √(2 / π) * Real.logb u n / √n) := by
  sorry

/-! ## 7. Theorem C: explicit form of the harmonics -/

/-- For `u > 1` there is exactly one `α` with `IsAlpha u α`, and for it there is exactly one `β` with
`IsBeta u α β`. -/
theorem exists_unique_entire_solutions (u : ℝ) (hu : 1 < u) :
    (∃! α : ℂ → ℂ, IsAlpha u α) ∧ ∀ α : ℂ → ℂ, IsAlpha u α → ∃! β : ℂ → ℂ, IsBeta u α β := by
  sorry

/-- For `u > 1` and the functions `α`, `β`, the identity
`α(uz) α(z) + β(uz) α(z) - β(z) α(uz) = 1` holds for all complex `z`. -/
theorem wronskian_eq_one (u : ℝ) (hu : 1 < u) (α β : ℂ → ℂ) (hα : IsAlpha u α)
    (hβ : IsBeta u α β) (z : ℂ) :
    α (u * z) * α z + β (u * z) * α z - β z * α (u * z) = 1 := by
  sorry

/-- For `u > 1` and `x ≥ 0`, `E e^{-xZ} = 1 / (α(x) α(ux))`, where neither factor is zero. -/
theorem laplace_limitVar (u : ℝ) (hu : 1 < u) (α : ℂ → ℂ) (hα : IsAlpha u α) (x : ℝ)
    (hx : 0 ≤ x) :
    α x ≠ 0 ∧ α (u * x) ≠ 0 ∧
      ((∫ p, Real.exp (-(x * limitVar u p)) ∂pairLaw : ℝ) : ℂ) = 1 / (α x * α (u * x)) := by
  sorry

/-- For `u > 1` and `x > 0`, the series in `Per(x)` converges and `Per(ux) = Per(x)`. -/
theorem per_mul_self (u : ℝ) (hu : 1 < u) (α β : ℂ → ℂ) (hα : IsAlpha u α)
    (hβ : IsBeta u α β) (x : ℝ) (hx : 0 < x) :
    Summable (fun k : ℕ => 1 / (α (u ^ k * x) * α (u ^ (k + 1) * x))) ∧
      per u α β (u * x) = per u α β x := by
  sorry

/-- For `u > 1` and every nonzero integer `m`,
`∫_0^1 Per(u^w) e^{-2πimw} dw = Γ(1 - iθ_m) Ĥ_u(-m)` and `Ĥ_u(m) = E[Z^{-iθ_m}] / (2πim)`. -/
theorem per_harmonics (u : ℝ) (hu : 1 < u) (α β : ℂ → ℂ) (hα : IsAlpha u α)
    (hβ : IsBeta u α β) (m : ℤ) (hm : m ≠ 0) :
    ∫ w in (0 : ℝ)..1, per u α β (u ^ w) * Complex.exp (-(2 * π * Complex.I * m * w)) =
        Complex.Gamma (1 - Complex.I * theta u m) * harmonic u (-m) ∧
      harmonic u m = (∫ p, (limitVar u p : ℂ) ^ (-(Complex.I * theta u m)) ∂pairLaw) /
        (2 * π * Complex.I * m) := by
  sorry

/-! ## 8. Supporting identities for the definitions -/

/-- The survival probability equals the binomial expression `b_n`, for `n ≥ 1`. -/
theorem survProb_eq_centralWeight (n : ℕ) (hn : 1 ≤ n) : survProb n = centralWeight n := by
  sorry

/-- Under `driveLaw` the process `chain` is the Markov chain started at `0` with transition
probabilities `stepProb`: every finite path `y 0 = 0, y 1, …, y n` has the product of its transition
probabilities as its probability. -/
theorem chain_path_law (n : ℕ) (y : ℕ → ℕ) (hy : y 0 = 0) :
    driveLaw {ω | ∀ t ≤ n, chain ω t = y t} =
      ENNReal.ofReal (∏ t ∈ Finset.range n, stepProb (y t) (y (t + 1))) := by
  sorry

end LumpSumPeriodicCorrectionNeverConstant
