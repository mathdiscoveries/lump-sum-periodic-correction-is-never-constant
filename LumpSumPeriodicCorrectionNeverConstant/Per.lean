/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Laplace
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The function `Per`

Let `u > 1` and `x > 0`, and let `α` and `β` be the entire solutions of `IsAlpha` and `IsBeta`. Then
`Per(x)` is the limit of `log_u y + β(y)/α(y)` along `y = u^k x`, as `k → ∞`. The Wronskian identity gives
the increments of this sequence, and the bound `E e^{-yZ} ≤ e^{-y}` gives the convergence of the series.
Shifting the sequence by one step gives `Per(ux) = Per(x)`.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology

/-- The Laplace transform of `Z` in terms of `α`. -/
noncomputable def lapZ (u x : ℝ) : ℝ := 1 / (aR u x * aR u (u * x))

/-- The function `log_u x + β(x)/α(x)`. -/
noncomputable def quo (u x : ℝ) : ℝ := Real.logb u x + bR u x / aR u x

/-- The real form of `Per`. -/
noncomputable def perR (u x : ℝ) : ℝ := quo u x + ∑' k : ℕ, lapZ u (u ^ k * x)

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem lapZ_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lapZ u x := by
  have h1 := aR_pos hu hx
  have h2 := aR_pos hu (show 0 ≤ u * x by positivity)
  unfold lapZ; positivity

/-- `E e^{-xZ} ≤ e^{-x}` for `x ≥ 0`. -/
theorem lapZ_le_exp {x : ℝ} (hx : 0 ≤ x) : lapZ u x ≤ Real.exp (-x) := by
  have h1 := one_le_aR hu hx
  have h2 := exp_le_aR hu hx
  have h3 := Real.exp_pos x
  unfold lapZ
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le h3 ?_
  nlinarith

theorem quo_mul {x : ℝ} (hx : 0 < x) : quo u (u * x) = quo u x + lapZ u x := by
  have hu0 : 0 < u := by linarith
  have h1 := (aR_pos hu hx.le).ne'
  have h2 := (aR_pos hu (show 0 ≤ u * x by positivity)).ne'
  have h3 := wronskian_real hu x
  unfold quo lapZ
  rw [Real.logb_mul hu0.ne' hx.ne', Real.logb_self_eq_one hu]
  field_simp
  linear_combination h3

theorem quo_pow {x : ℝ} (hx : 0 < x) (K : ℕ) :
    quo u (u ^ K * x) = quo u x + ∑ k ∈ Finset.range K, lapZ u (u ^ k * x) := by
  have hu0 : 0 < u := by linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, pow_succ', mul_assoc, quo_mul hu (by positivity)]

theorem exp_neg_pow_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-(u ^ k * x)) ≤ x⁻¹ * u⁻¹ ^ k := by
  have hu0 : 0 < u := by linarith
  have h : 0 < u ^ k * x := by positivity
  rw [Real.exp_neg, inv_pow, ← mul_inv, mul_comm x]
  exact inv_anti₀ h (by have := Real.add_one_le_exp (u ^ k * x); linarith)

theorem summable_lapZ {x : ℝ} (hx : 0 < x) : Summable fun k : ℕ => lapZ u (u ^ k * x) := by
  have hr := inv_mem hu
  refine Summable.of_nonneg_of_le (fun k => lapZ_nonneg hu (by positivity)) (fun k => ?_)
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left x⁻¹)
  exact (lapZ_le_exp hu (by positivity)).trans (exp_neg_pow_le hu hx k)

theorem tendsto_quo {x : ℝ} (hx : 0 < x) :
    Tendsto (fun K : ℕ => quo u (u ^ K * x)) atTop (𝓝 (perR u x)) := by
  simp only [quo_pow hu hx]
  exact (summable_lapZ hu hx).hasSum.tendsto_sum_nat.const_add _

theorem perR_mul {x : ℝ} (hx : 0 < x) : perR u (u * x) = perR u x := by
  have hu0 : 0 < u := by linarith
  refine tendsto_nhds_unique (tendsto_quo hu (show 0 < u * x by positivity)) ?_
  refine ((tendsto_quo hu hx).comp (tendsto_add_atTop_nat 1)).congr fun K => ?_
  simp only [Function.comp_apply]
  rw [pow_succ, mul_assoc]

theorem continuousOn_perR : ContinuousOn (perR u) (Set.Ioi 0) := by
  have hu0 : 0 < u := by linarith
  have hr := inv_mem hu
  have ha := continuous_aR hu
  have hb := continuous_bR hu
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.add ?_ (hb.continuousOn.div ha.continuousOn fun x hx =>
      (aR_pos hu (le_of_lt hx)).ne')
    exact (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0)).div_const _
  · intro x hx
    have hx : 0 < x := hx
    refine ContinuousAt.continuousWithinAt ?_
    have hO : Set.Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
    refine ContinuousOn.continuousAt (s := Set.Ioi (x / 2)) ?_ hO
    refine continuousOn_tsum (u := fun k : ℕ => (x / 2)⁻¹ * u⁻¹ ^ k) (fun k => ?_)
      ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left _) (fun k y hy => ?_)
    · unfold lapZ
      refine ContinuousOn.div continuousOn_const ?_ fun y hy => ?_
      · have h1 : Continuous fun y : ℝ => aR u (u ^ k * y) := by fun_prop
        have h2 : Continuous fun y : ℝ => aR u (u * (u ^ k * y)) := by fun_prop
        exact (h1.mul h2).continuousOn
      · have hy : x / 2 < y := hy
        have hy0 : 0 < y := by linarith
        exact mul_ne_zero (aR_pos hu (by positivity)).ne' (aR_pos hu (by positivity)).ne'
    · have hy : x / 2 < y := hy
      have hy0 : 0 < y := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (lapZ_nonneg hu (by positivity))]
      refine (lapZ_le_exp hu (by positivity)).trans ((exp_neg_pow_le hu hy0 k).trans ?_)
      have := hr.1
      gcongr

theorem per_eq {α β : ℂ → ℂ} (hα : IsAlpha u α) (hβ : IsBeta u α β) (x : ℝ) :
    per u α β x = (perR u x : ℂ) := by
  have e1 := isAlpha_unique hu hα (isAlpha_alphaFn hu)
  subst e1
  have e2 := isBeta_unique hu hβ (isBeta_betaFn hu)
  subst e2
  unfold per perR quo lapZ
  rw [Complex.ofReal_add, Complex.ofReal_tsum, alphaFn_ofReal, betaFn_ofReal]
  push_cast
  congr 1
  refine tsum_congr fun k => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    alphaFn_ofReal, alphaFn_ofReal, pow_succ', mul_assoc]

end

/-- For `u > 1` and `x > 0`, the series in `Per(x)` converges and `Per(ux) = Per(x)`. -/
theorem per_mul_self (u : ℝ) (hu : 1 < u) (α β : ℂ → ℂ) (hα : IsAlpha u α)
    (hβ : IsBeta u α β) (x : ℝ) (hx : 0 < x) :
    Summable (fun k : ℕ => 1 / (α (u ^ k * x) * α (u ^ (k + 1) * x))) ∧
      per u α β (u * x) = per u α β x := by
  refine ⟨?_, ?_⟩
  · have e1 := isAlpha_unique hu hα (isAlpha_alphaFn hu)
    subst e1
    refine (Complex.summable_ofReal.2 (summable_lapZ hu hx)).congr fun k => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      alphaFn_ofReal, alphaFn_ofReal, pow_succ', mul_assoc]
    unfold lapZ; push_cast; rfl
  · rw [per_eq hu hα hβ, per_eq hu hα hβ, perR_mul hu hx]

end LumpSumPeriodicCorrectionNeverConstant
