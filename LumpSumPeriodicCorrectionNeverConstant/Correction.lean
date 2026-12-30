/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.LimitVariable
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Regularity of the correction `H_u`

For `u > 1` the logarithm `log_u Z` is almost surely positive, is integrable and has no atoms. This
gives existence, boundedness, continuity and periodicity of `H_u`, and the sum of the tail
probabilities of `Z` along a geometric progression.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology

/-- The variable `log_u Z`. -/
noncomputable def logVar (u : ℝ) (p : (ℕ → unitInterval) × (ℕ → unitInterval)) : ℝ :=
  Real.logb u (limitVar u p)

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem measurable_logVar : Measurable (logVar u) := by
  unfold logVar Real.logb
  exact (measurable_limitVar hu).log.div_const _

theorem ae_one_lt : ∀ᵐ p ∂pairLaw, 1 < limitVar u p :=
  (limitVar_facts u hu).1.mono fun _ h => h.2.2

theorem ae_logVar_pos : ∀ᵐ p ∂pairLaw, 0 < logVar u p :=
  (ae_one_lt hu).mono fun _ h => Real.logb_pos hu h

theorem integrable_logVar : Integrable (logVar u) pairLaw := by
  have hl : 0 < Real.log u := Real.log_pos hu
  refine Integrable.mono' ((limitVar_facts u hu).2.1.div_const (Real.log u))
    (measurable_logVar hu).aestronglyMeasurable ?_
  filter_upwards [ae_one_lt hu, ae_logVar_pos hu] with p h1 h2
  rw [Real.norm_eq_abs, abs_of_pos h2]
  unfold logVar Real.logb
  have := Real.log_le_sub_one_of_pos (show 0 < limitVar u p by linarith)
  gcongr
  linarith

theorem ae_logVar_ne (x : ℝ) : ∀ᵐ p ∂pairLaw, logVar u p ≠ x := by
  have h := (limitVar_facts u hu).2.2.2 (u ^ x)
  have h' : ∀ᵐ p ∂pairLaw, limitVar u p ≠ u ^ x := by
    rw [ae_iff]; simpa using h
  filter_upwards [h', ae_one_lt hu] with p h1 h2 h3
  apply h1
  rw [← h3, logVar, Real.rpow_logb (by linarith) hu.ne' (by linarith)]

theorem measurable_ceil_sub (s : ℝ) : Measurable fun p => (⌈s - logVar u p⌉ : ℝ) :=
  (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
    (Int.measurable_ceil.comp (measurable_const.sub (measurable_logVar hu)))

theorem ceil_bound (s : ℝ) {p} (h : 0 < logVar u p) :
    |(⌈s - logVar u p⌉ : ℝ)| ≤ |s| + logVar u p + 1 := by
  have h1 := Int.le_ceil (s - logVar u p)
  have h2 := Int.ceil_lt_add_one (s - logVar u p)
  have h3 := neg_abs_le s
  have h4 := le_abs_self s
  rw [abs_le]; constructor <;> linarith

theorem integrable_ceil (s : ℝ) : Integrable (fun p => (⌈s - logVar u p⌉ : ℝ)) pairLaw := by
  refine Integrable.mono' (((integrable_const |s|).add (integrable_logVar hu)).add
    (integrable_const 1)) (measurable_ceil_sub hu s).aestronglyMeasurable ?_
  filter_upwards [ae_logVar_pos hu] with p hp using ceil_bound hu s hp

theorem correction_bounds (s : ℝ) : -∫ p, logVar u p ∂pairLaw ≤ correction u s ∧
    correction u s ≤ 1 - ∫ p, logVar u p ∂pairLaw := by
  have hi := integrable_logVar hu
  have e : correction u s = ∫ p, (⌈s - logVar u p⌉ : ℝ) ∂pairLaw - s := rfl
  have h1 : ∫ p, (s - logVar u p) ∂pairLaw ≤ ∫ p, (⌈s - logVar u p⌉ : ℝ) ∂pairLaw :=
    integral_mono ((integrable_const _).sub hi) (integrable_ceil hu s) fun p => Int.le_ceil _
  have h2 : ∫ p, (⌈s - logVar u p⌉ : ℝ) ∂pairLaw ≤ ∫ p, (s + 1 - logVar u p) ∂pairLaw := by
    refine integral_mono (integrable_ceil hu s) ((integrable_const _).sub hi) fun p => ?_
    have := (Int.ceil_lt_add_one (s - logVar u p)).le
    simp only [Pi.sub_apply]
    linarith
  rw [integral_sub (integrable_const _) hi] at h1 h2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  rw [e]
  constructor <;> linarith

theorem periodic_correction : Function.Periodic (correction u) 1 := by
  intro s
  have e : ∀ s, correction u s = ∫ p, (⌈s - logVar u p⌉ : ℝ) ∂pairLaw - s := fun _ => rfl
  have h : ∀ p, (⌈s + 1 - logVar u p⌉ : ℝ) = ⌈s - logVar u p⌉ + 1 := fun p => by
    rw [show s + 1 - logVar u p = s - logVar u p + 1 by ring, Int.ceil_add_one]; push_cast; rfl
  rw [e, e]
  simp only [h]
  rw [integral_add (integrable_ceil hu s) (integrable_const _)]
  simp

theorem continuous_correction : Continuous (correction u) := by
  refine Continuous.sub ?_ continuous_id
  rw [continuous_iff_continuousAt]
  intro s
  refine tendsto_integral_filter_of_dominated_convergence (fun p => |s| + 1 + logVar u p + 1)
    (Eventually.of_forall fun t => (measurable_ceil_sub hu t).aestronglyMeasurable) ?_
    (((integrable_const _).add (integrable_logVar hu)).add (integrable_const 1)) ?_
  · filter_upwards [Metric.ball_mem_nhds s one_pos] with t ht
    filter_upwards [ae_logVar_pos hu] with p hp
    refine (ceil_bound hu t hp).trans ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have : |t| ≤ |s| + |t - s| := by
      have := abs_add_le s (t - s); rwa [add_sub_cancel] at this
    linarith
  · have h : ∀ᵐ p ∂pairLaw, ∀ n : ℤ, logVar u p ≠ s - n :=
      ae_all_iff.2 fun n => ae_logVar_ne hu _
    filter_upwards [h] with p hp
    have hz : ∀ᶠ t in 𝓝 s, ⌈t - logVar u p⌉ = ⌈s - logVar u p⌉ := by
      have h1 := (Int.ceil_lt_add_one (s - logVar u p))
      have h2 : s - logVar u p < ⌈s - logVar u p⌉ :=
        lt_of_le_of_ne (Int.le_ceil _) fun h => hp _ (by rw [← h]; ring)
      filter_upwards [eventually_lt_nhds (show s < ⌈s - logVar u p⌉ + logVar u p by linarith),
        eventually_gt_nhds (show ⌈s - logVar u p⌉ - 1 + logVar u p < s by linarith)] with t h3 h4
      rw [Int.ceil_eq_iff]
      constructor <;> linarith
    exact tendsto_const_nhds.congr' (hz.mono fun t ht => congrArg (fun n : ℤ => (n : ℝ)) ht.symm)

/-- For `θ > 0`, the probability of `Z ≥ u^{θ+k}` is at most `u^{-k} E Z`. -/
theorem tail_le {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    pairLaw.real {p | u ^ (θ + k) ≤ limitVar u p} ≤ (∫ p, limitVar u p ∂pairLaw) * u⁻¹ ^ k := by
  have hu0 : 0 < u := by linarith
  have hf := limitVar_facts u hu
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := pairLaw) (f := limitVar u)
    ((ae_one_lt hu).mono fun p hp => by simp only [Pi.zero_apply]; linarith) hf.2.1 (u ^ (θ + k))
  have h2 : (u : ℝ) ^ k ≤ u ^ (θ + k) := by
    rw [← Real.rpow_natCast u k]
    exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
  have h3 : 0 < u ^ k := pow_pos hu0 k
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h3]
  have h4 : 0 ≤ pairLaw.real {p | u ^ (θ + k) ≤ limitVar u p} := measureReal_nonneg
  nlinarith

/-- For `0 < θ ≤ 1` the probabilities of `Z ≥ u^{θ+k}`, `k ≥ 0`, sum to `1 - θ - H_u(θ)`. -/
theorem tail_hasSum {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    HasSum (fun k : ℕ => pairLaw.real {p | u ^ (θ + k) ≤ limitVar u p})
      (1 - θ - correction u θ) := by
  have hu0 : 0 < u := by linarith
  set F : ℕ → (ℕ → unitInterval) × (ℕ → unitInterval) → ℝ := fun k =>
    {p | u ^ (θ + k) ≤ limitVar u p}.indicator fun _ => 1 with hF
  have hms : ∀ k : ℕ, MeasurableSet {p | u ^ (θ + k) ≤ limitVar u p} := fun k =>
    measurableSet_le measurable_const (measurable_limitVar hu)
  have hFi : ∀ k, Integrable (F k) pairLaw := fun k => (integrable_const _).indicator (hms k)
  have hFv : ∀ k, ∫ p, F k p ∂pairLaw = pairLaw.real {p | u ^ (θ + k) ≤ limitVar u p} := fun k => by
    rw [hF, integral_indicator_const _ (hms k)]; simp
  have hFn : ∀ k p, ‖F k p‖ = F k p := fun k p => by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hr := inv_mem hu
  have hsum : Summable fun k => ∫ p, ‖F k p‖ ∂pairLaw := by
    simp only [hFn, hFv]
    exact Summable.of_nonneg_of_le (fun k => measureReal_nonneg) (fun k => tail_le hu h0 k)
      ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left _)
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  simp only [hFv] at h
  convert h using 1
  have e : ∀ᵐ p ∂pairLaw, ∑' k, F k p = 1 - (⌈θ - logVar u p⌉ : ℝ) := by
    filter_upwards [ae_one_lt hu, ae_logVar_pos hu] with p hp1 hp
    have hle : 0 ≤ 1 - ⌈θ - logVar u p⌉ := by
      have : ⌈θ - logVar u p⌉ ≤ 1 := Int.ceil_le.2 (by push_cast; linarith)
      omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hle
    have hk : ∀ k : ℕ, F k p = if k < m then 1 else 0 := by
      intro k
      have h2 : u ^ (θ + k) ≤ limitVar u p ↔ k < m := by
        have h3 : u ^ (θ + k) ≤ limitVar u p ↔ θ + k ≤ logVar u p := by
          unfold logVar; rw [Real.le_logb_iff_rpow_le hu (by linarith)]
        have h4 : θ + k ≤ logVar u p ↔ ⌈θ - logVar u p⌉ ≤ -(k : ℤ) := by
          rw [Int.ceil_le]; push_cast; constructor <;> intro h <;> linarith
        rw [h3, h4]; omega
      simp only [hF, Set.indicator, Set.mem_ofPred_eq, h2]
    simp only [hk]
    have hm' : (1 : ℝ) - ⌈θ - logVar u p⌉ = m := by exact_mod_cast hm
    rw [hm', tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
      · simp
      · intro k hk; simp at hk; simp [hk]
    · intro k hk; simp at hk; simp [hk]
  rw [integral_congr_ae e, integral_sub (integrable_const _) (integrable_ceil hu θ)]
  have e2 : correction u θ = ∫ p, (⌈θ - logVar u p⌉ : ℝ) ∂pairLaw - θ := rfl
  rw [e2]; simp

end

/-- For `u > 1` the expectation that defines `H_u(s)` exists for every real `s`, and `H_u` is a
bounded continuous `1`-periodic function. -/
theorem correction_regular (u : ℝ) (hu : 1 < u) :
    (∀ s : ℝ, Integrable (fun p => (⌈s - Real.logb u (limitVar u p)⌉ : ℝ)) pairLaw) ∧
      (∃ C : ℝ, ∀ s : ℝ, |correction u s| ≤ C) ∧
      Continuous (correction u) ∧ Function.Periodic (correction u) 1 := by
  refine ⟨integrable_ceil hu, ⟨|∫ p, logVar u p ∂pairLaw| + 1, fun s => ?_⟩,
    continuous_correction hu, periodic_correction hu⟩
  have h := correction_bounds hu s
  have h1 := neg_abs_le (∫ p, logVar u p ∂pairLaw)
  have h2 := le_abs_self (∫ p, logVar u p ∂pairLaw)
  rw [abs_le]; constructor <;> linarith

end LumpSumPeriodicCorrectionNeverConstant
