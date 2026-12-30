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
# Definitions

The price walk and the win probability, the chain `Y` with the variable `Z` and the correction
`H_u`, and the two entire functions with `Per`. The text of the definitions is the same as in
`Challenge.lean`.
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

end LumpSumPeriodicCorrectionNeverConstant
