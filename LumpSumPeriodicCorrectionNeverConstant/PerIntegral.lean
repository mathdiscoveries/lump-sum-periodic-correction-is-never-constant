/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Correction
public import LumpSumPeriodicCorrectionNeverConstant.Per
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# `Per` as an exponential average of `H_u`

For `u > 1`, `x > 0` and an exponential variable `t` with mean `1`, `Per(x)` is the expectation of
`H_u(log_u t - log_u x) + log_u t`.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology

/-- The density `e^{-t}` as a nonnegative real. -/
noncomputable def expDens (t : ℝ) : NNReal := (Real.exp (-t)).toNNReal

theorem measurable_expDens : Measurable expDens :=
  (measurable_id.neg.exp).real_toNNReal

/-- The exponential law with mean `1`. -/
noncomputable def expLaw : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun t => (expDens t : ENNReal)

theorem coe_expDens (t : ℝ) : (expDens t : ℝ) = Real.exp (-t) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem integral_expLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ t, g t ∂expLaw = ∫ t in Set.Ioi 0, Real.exp (-t) • g t := by
  unfold expLaw
  rw [integral_withDensity_eq_integral_smul measurable_expDens]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [NNReal.smul_def, coe_expDens]

theorem integrable_expLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g expLaw ↔ IntegrableOn (fun t => Real.exp (-t) • g t) (Set.Ioi 0) := by
  unfold expLaw
  rw [integrable_withDensity_iff_integrable_smul measurable_expDens]
  simp only [NNReal.smul_def, coe_expDens]
  rfl

instance : IsProbabilityMeasure expLaw := by
  constructor
  unfold expLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : ∀ t, (expDens t : ENNReal) = ENNReal.ofReal (Real.exp (-t)) := fun t => rfl
  simp only [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero]
  simp

theorem ae_expLaw_pos : ∀ᵐ t ∂expLaw, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem integrable_log_expLaw : Integrable Real.log expLaw := by
  rw [integrable_expLaw]
  have h1 := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
  have h2 := (Real.GammaIntegral_convergent (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul 2
  refine Integrable.mono' (h1.add h2) ?_ ?_
  · exact ((measurable_id.neg.exp).smul Real.measurable_log).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    have hs : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht _
    have hl : |Real.log t| ≤ t + 2 * t ^ (-(1 / 2) : ℝ) := by
      have h3 := Real.log_le_sub_one_of_pos ht
      have h4 := Real.log_le_sub_one_of_pos hs
      rw [Real.log_rpow ht] at h4
      rw [abs_le]; constructor <;> linarith
    simp only [Pi.add_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    rw [abs_of_pos (Real.exp_pos _), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    have := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-t)).le
    linarith

theorem integrable_logb_expLaw (u : ℝ) : Integrable (Real.logb u) expLaw :=
  integrable_log_expLaw.div_const _

/-- `P(t > y) = e^{-y}` for `y ≥ 0`. -/
theorem integral_ind_expLaw {y : ℝ} (hy : 0 ≤ y) :
    ∫ t, (if y < t then (1 : ℝ) else 0) ∂expLaw = Real.exp (-y) := by
  rw [integral_expLaw, ← integral_exp_neg_Ioi y]
  have e : (fun t => Real.exp (-t) • (if y < t then (1 : ℝ) else 0)) =
      (Set.Ioi y).indicator fun t => Real.exp (-t) := by
    funext t
    simp only [Set.indicator, Set.mem_Ioi, smul_eq_mul]
    split_ifs <;> simp
  have hs : Set.Ioi 0 ∩ Set.Ioi y = Set.Ioi y :=
    Set.inter_eq_right.2 fun t ht => lt_of_le_of_lt hy ht
  rw [e, setIntegral_indicator measurableSet_Ioi, hs]

section

variable {u : ℝ} (hu : 1 < u)
include hu

/-- The truncated count. -/
theorem count_eq (K : ℕ) (c : ℤ) :
    ∑ j ∈ Finset.range (2 * K), (if (j : ℤ) - K < c then (1 : ℝ) else 0) - K =
      ((max (-(K : ℤ)) (min K c) : ℤ) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have e : (Finset.range (2 * K)).filter (fun j : ℕ => (j : ℤ) - K < c) =
      Finset.range (min (2 * K) (c + K).toNat) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e, Finset.card_range]
  have : ((min (2 * K) (c + K).toNat : ℕ) : ℤ) - K = max (-(K : ℤ)) (min K c) := by omega
  rw [← this]; push_cast; rfl

/-- The increment of `log_u y + β(y)/α(y)` over `2K` steps as a finite sum. -/
theorem sum_lapZ_eq {x : ℝ} (hx : 0 < x) (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), lapZ u (u ^ j * (u⁻¹ ^ K * x)) - K =
      quo u (u ^ K * x) - Real.logb u x - bR u (u⁻¹ ^ K * x) / aR u (u⁻¹ ^ K * x) := by
  have hu0 : 0 < u := by linarith
  have hr := (inv_mem hu).1
  have h := quo_pow hu (show 0 < u⁻¹ ^ K * x by positivity) (2 * K)
  have e : u ^ (2 * K) * (u⁻¹ ^ K * x) = u ^ K * x := by
    rw [two_mul, pow_add, inv_pow]; field_simp
  have e2 : quo u (u⁻¹ ^ K * x) =
      Real.logb u x - K + bR u (u⁻¹ ^ K * x) / aR u (u⁻¹ ^ K * x) := by
    unfold quo
    rw [Real.logb_mul (by positivity) hx.ne', inv_pow, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one hu]
    ring
  rw [e, e2] at h
  linarith

theorem perR_eq_integral {x : ℝ} (hx : 0 < x) : perR u x =
    ∫ t, (correction u (Real.logb u t - Real.logb u x) + Real.logb u t) ∂expLaw := by
  have hu0 : 0 < u := by linarith
  have hr := inv_mem hu
  set ν := pairLaw.prod expLaw with hν
  set τ : ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ → ℝ := fun q =>
    Real.logb u q.2 - Real.logb u x - logVar u q.1 with hτ
  have hτm : Measurable τ :=
    ((((Real.measurable_log.div_const _).comp measurable_snd)).sub_const _).sub
      ((measurable_logVar hu).comp measurable_fst)
  have hi1 : Integrable (fun q : ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ =>
      Real.logb u q.2) ν := (integrable_logb_expLaw u).comp_snd pairLaw
  have hi2 : Integrable (fun q : ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ =>
      logVar u q.1) ν := (integrable_logVar hu).comp_fst expLaw
  have hτi : Integrable τ ν := (hi1.sub (integrable_const _)).sub hi2
  have hcm : Measurable fun q => (⌈τ q⌉ : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_ceil.comp hτm)
  have hcb : ∀ q, |(⌈τ q⌉ : ℝ)| ≤ |τ q| + 1 := fun q => by
    have h1 := Int.le_ceil (τ q)
    have h2 := Int.ceil_lt_add_one (τ q)
    have h3 := neg_abs_le (τ q)
    have h4 := le_abs_self (τ q)
    rw [abs_le]; constructor <;> linarith
  have hbi : Integrable (fun q => |τ q| + 1) ν := hτi.abs.add (integrable_const 1)
  have hci : Integrable (fun q => (⌈τ q⌉ : ℝ)) ν :=
    Integrable.mono' hbi hcm.aestronglyMeasurable (Eventually.of_forall hcb)
  -- the truncated counts
  set G : ℕ → ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ → ℝ := fun K q =>
    ∑ j ∈ Finset.range (2 * K),
      (if u ^ j * (u⁻¹ ^ K * x) * limitVar u q.1 < q.2 then (1 : ℝ) else 0) - K with hG
  have hms : ∀ y : ℝ, MeasurableSet {q : ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ |
      y * limitVar u q.1 < q.2} := fun y =>
    measurableSet_lt (((measurable_limitVar hu).comp measurable_fst).const_mul y) measurable_snd
  have hIm : ∀ y : ℝ, Measurable fun q : ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ =>
      (if y * limitVar u q.1 < q.2 then (1 : ℝ) else 0) := fun y =>
    Measurable.ite (hms y) measurable_const measurable_const
  have hIi : ∀ y : ℝ, Integrable (fun q : ((ℕ → unitInterval) × (ℕ → unitInterval)) × ℝ =>
      (if y * limitVar u q.1 < q.2 then (1 : ℝ) else 0)) ν := fun y =>
    Integrable.of_bound (hIm y).aestronglyMeasurable 1
      (Eventually.of_forall fun q => by split_ifs <;> simp)
  have hGm : ∀ K, Measurable (G K) := fun K =>
    (Finset.measurable_sum _ fun j _ => hIm _).sub_const _
  have hGint : ∀ K, ∫ q, G K q ∂ν =
      quo u (u ^ K * x) - Real.logb u x - bR u (u⁻¹ ^ K * x) / aR u (u⁻¹ ^ K * x) := by
    intro K
    rw [← sum_lapZ_eq hu hx K]
    simp only [hG]
    rw [integral_sub (integrable_finset_sum _ fun j _ => hIi _) (integrable_const _),
      integral_finset_sum _ fun j _ => hIi _]
    simp only [integral_const, probReal_univ, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hy : 0 ≤ u ^ j * (u⁻¹ ^ K * x) := by have := hr.1; positivity
    rw [hν, integral_prod _ (hIi _), lapZ, ← integral_exp_limitVar hu hy]
    refine integral_congr_ae ((ae_one_lt hu).mono fun p hp => ?_)
    have hp : 1 < limitVar u p := hp
    simp only
    exact integral_ind_expLaw (mul_nonneg hy (by linarith))
  have hae : ∀ᵐ q ∂ν, 0 < q.2 ∧ 1 < limitVar u q.1 :=
    (Measure.quasiMeasurePreserving_snd.ae ae_expLaw_pos).and
      (Measure.quasiMeasurePreserving_fst.ae (ae_one_lt hu))
  have hGc : ∀ᵐ q ∂ν, ∀ K : ℕ, G K q = ((max (-(K : ℤ)) (min K ⌈τ q⌉) : ℤ) : ℝ) := by
    filter_upwards [hae] with q ⟨h1, h2⟩ K
    rw [← count_eq hu]
    simp only [hG]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : 0 < limitVar u q.1 := by linarith
    have h3 : u ^ j * (u⁻¹ ^ K * x) * limitVar u q.1 < q.2 ↔ (j : ℤ) - K < ⌈τ q⌉ := by
      rw [Int.lt_ceil, ← Real.logb_lt_logb_iff hu (by have := hr.1; positivity) h1,
        Real.logb_mul (by have := hr.1; positivity) hz.ne',
        Real.logb_mul (by positivity) (by have := hr.1; positivity),
        Real.logb_mul (by have := hr.1; positivity) hx.ne', inv_pow, Real.logb_inv, Real.logb_pow,
        Real.logb_pow, Real.logb_self_eq_one hu, hτ]
      simp only [logVar]
      push_cast
      constructor <;> intro h <;> linarith
    simp only [h3]
  have hlim : Tendsto (fun K => ∫ q, G K q ∂ν) atTop (𝓝 (∫ q, (⌈τ q⌉ : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => |τ q| + 1)
      (fun K => (hGm K).aestronglyMeasurable) hbi (fun K => ?_) ?_
    · filter_upwards [hGc] with q hq
      rw [hq K, Real.norm_eq_abs]
      refine le_trans ?_ (hcb q)
      rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_le]
      rcases abs_cases ⌈τ q⌉ with h | h <;> rw [abs_le] <;> constructor <;> omega
    · filter_upwards [hGc] with q hq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈τ q⌉.natAbs] with K hK
      rw [hq K]; congr 1; omega
  have hlim2 : Tendsto (fun K => ∫ q, G K q ∂ν) atTop (𝓝 (perR u x - Real.logb u x - 0)) := by
    simp only [hGint]
    refine ((tendsto_quo hu hx).sub_const _).sub ?_
    have h0 : Tendsto (fun K : ℕ => u⁻¹ ^ K * x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const x
    have hb := ((continuous_bR hu).tendsto 0).comp h0
    have ha := ((continuous_aR hu).tendsto 0).comp h0
    rw [bR_zero hu] at hb
    rw [aR_zero hu] at ha
    have h := hb.div ha one_ne_zero
    rw [zero_div] at h
    exact h
  have h1 := tendsto_nhds_unique hlim2 hlim
  rw [hν, integral_prod_symm _ (hν ▸ hci)] at h1
  have h2 : ∀ t : ℝ, ∫ p, (⌈τ (p, t)⌉ : ℝ) ∂pairLaw =
      correction u (Real.logb u t - Real.logb u x) + Real.logb u t - Real.logb u x := by
    intro t
    have e : correction u (Real.logb u t - Real.logb u x) =
      ∫ p, (⌈Real.logb u t - Real.logb u x - logVar u p⌉ : ℝ) ∂pairLaw -
        (Real.logb u t - Real.logb u x) := rfl
    rw [e]; simp only [hτ]; ring
  simp only [h2] at h1
  obtain ⟨C, hC⟩ := (correction_regular u hu).2.1
  have hHi : Integrable (fun t => correction u (Real.logb u t - Real.logb u x)) expLaw :=
    Integrable.of_bound ((continuous_correction hu).measurable.comp
      ((Real.measurable_log.div_const _).sub_const _)).aestronglyMeasurable C
      (Eventually.of_forall fun t => hC _)
  have hsum : Integrable (fun t => correction u (Real.logb u t - Real.logb u x) +
      Real.logb u t) expLaw := hHi.add (integrable_logb_expLaw u)
  rw [integral_sub hsum (integrable_const _)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

end

end LumpSumPeriodicCorrectionNeverConstant
