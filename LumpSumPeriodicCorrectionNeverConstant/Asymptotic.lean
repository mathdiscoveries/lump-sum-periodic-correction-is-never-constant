/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Expansion
public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# The first-order asymptotics of the win probability

The binomial weight satisfies `b_n ~ √(2/(πn))`, by the product of Wallis. For fixed
real `u > 1`, the expansion and the boundedness of `H_u` give `p_n ~ √(2/π) log_u(n) / √n`.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology
open scoped Real

/-- The square of the even weight, times `2m+1`, times the product of Wallis is `1`. -/
theorem stay_sq_mul_W (m : ℕ) : stay (2 * m) ^ 2 * (2 * m + 1) * Real.Wallis.W m = 1 := by
  induction m with
  | zero => simp [stay_zero, Real.Wallis.W]
  | succ m ih =>
    rw [Real.Wallis.W_succ]
    have h := stay_two_step m
    have hm : (0 : ℝ) < 2 * m + 2 := by positivity
    have e : stay (2 * (m + 1)) = (2 * m + 1) * stay (2 * m) / (2 * m + 2) := by
      rw [eq_div_iff hm.ne', mul_comm]; exact h
    rw [e]
    push_cast
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    refine Eq.trans ?_ ih
    field_simp
    ring

theorem tendsto_even : Tendsto (fun m : ℕ => stay (2 * m) ^ 2 * (2 * m + 1)) atTop (𝓝 (2 / π)) := by
  have h := Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  rw [inv_div] at h
  refine h.congr fun m => ?_
  have := stay_sq_mul_W m
  exact (eq_inv_of_mul_eq_one_left this).symm

/-- `(N+1) q(N)² → 2/π`. -/
theorem tendsto_stay_sq : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * stay N ^ 2) atTop (𝓝 (2 / π)) := by
  have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2 * b)).mono fun N hN => by omega
  have hc : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * m + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have hup : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 2) * stay (2 * m) ^ 2) atTop (𝓝 (2 / π)) := by
    have h := tendsto_even.mul (hc.const_add 1)
    rw [add_zero, mul_one] at h
    refine h.congr fun m => ?_
    have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hlo : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) * stay (2 * m + 2) ^ 2) atTop
      (𝓝 (2 / π)) := by
    have h := (tendsto_even.comp (tendsto_add_atTop_nat 1)).mul
      ((hc.comp (tendsto_add_atTop_nat 1)).const_mul 2 |>.const_sub 1)
    rw [mul_zero, sub_zero, mul_one] at h
    refine h.congr fun m => ?_
    have : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    push_cast
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlo.comp hdiv) (hup.comp hdiv)
    (fun N => ?_) (fun N => ?_)
  · have h1 : stay (2 * (N / 2) + 2) ≤ stay N := stay_antitone (by omega)
    have h2 : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by
      have : 2 * (N / 2) ≤ N := by omega
      exact_mod_cast this
    have h3 := stay_nonneg (2 * (N / 2) + 2)
    simp only [Function.comp_apply]
    gcongr
  · have h1 : stay N ≤ stay (2 * (N / 2)) := stay_antitone (by omega)
    have h2 : (N : ℝ) + 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) + 2 := by
      have : N + 1 ≤ 2 * (N / 2) + 2 := by omega
      exact_mod_cast this
    have h3 := stay_nonneg N
    simp only [Function.comp_apply]
    gcongr

theorem tendsto_sqrt_mul_centralWeight :
    Tendsto (fun n : ℕ => √n * centralWeight n) atTop (𝓝 √(2 / π)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ((Real.continuous_sqrt.tendsto _).comp tendsto_stay_sq).congr fun N => ?_
  simp only [Function.comp_apply]
  rw [centralWeight_succ, Real.sqrt_mul (by positivity), Real.sqrt_sq (stay_nonneg N)]
  push_cast; rfl

/-- For `u > 1`, `p_n ~ √(2/π) log_u(n) / √n` as `n → ∞`. -/
theorem win_probability_asymptotic (u : ℝ) (hu : 1 < u) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => winProbAt u n n)
      (fun n : ℕ => √(2 / π) * Real.logb u n / √n) := by
  obtain ⟨-, ⟨C, hC⟩, -, -⟩ := correction_regular u hu
  have hL : Tendsto (fun n : ℕ => Real.logb u n) atTop atTop :=
    (Real.tendsto_logb_atTop hu).comp tendsto_natCast_atTop_atTop
  have hp : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  have hv : ∀ᶠ n : ℕ in atTop, 0 < Real.logb u n ∧ 1 ≤ n :=
    (hL.eventually_gt_atTop 0).and (eventually_ge_atTop 1)
  refine (Asymptotics.isEquivalent_iff_tendsto_one (hv.mono fun n hn => ?_)).2 ?_
  · have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn.2)
    have := hn.1
    positivity
  -- the ratio `p_n / (b_n log_u n)` tends to `1`
  have hinv : Tendsto (fun n : ℕ => (Real.logb u n)⁻¹) atTop (𝓝 0) := hL.inv_tendsto_atTop
  have hH : Tendsto (fun n : ℕ => correction u (Real.logb u n) * (Real.logb u n)⁻¹) atTop
      (𝓝 0) := by
    refine bdd_le_mul_tendsto_zero' C (Eventually.of_forall fun n => hC _) hinv
  have h1 : Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n * (Real.logb u n)⁻¹) atTop
      (𝓝 1) := by
    have h := ((win_probability_expansion u hu).mul hinv).add (hH.const_add 1)
    simp only [mul_zero, zero_add, add_zero] at h
    refine h.congr' (hv.mono fun n hn => ?_)
    have := hn.1.ne'
    field_simp
    ring
  have h2 := h1.mul (tendsto_sqrt_mul_centralWeight.div_const √(2 / π))
  rw [div_self hp.ne', mul_one] at h2
  refine h2.congr' (hv.mono fun n hn => ?_)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h3 := hn.1.ne'
  have h4 : √((N + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h5 := (stay_pos N).ne'
  simp only [Pi.div_apply]
  rw [centralWeight_succ]
  field_simp

end LumpSumPeriodicCorrectionNeverConstant
