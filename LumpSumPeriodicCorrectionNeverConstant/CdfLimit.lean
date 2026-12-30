/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From Laplace transforms to distribution functions

Take finite sums with nonnegative weights and nonnegative sample values. Suppose that their Laplace
transforms converge, at every natural number including `0`, to that of a real random variable `Z` that
is almost surely nonnegative and has no atoms. If thresholds `y n` tend to a real number `y₀`, the total
weight of the sample values below `y n` tends to `P(Z < y₀)`.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology

/-- For `a < b`, the continuous function that is `0` below `a`, `1` above `b` and linear between. -/
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop

theorem ramp_nonneg (a b t : ℝ) : 0 ≤ ramp a b t := le_max_left _ _

theorem ramp_le_one (a b t : ℝ) : ramp a b t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_eq_zero {a b t : ℝ} (hab : a < b) (h : t ≤ a) : ramp a b t = 0 := by
  unfold ramp
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

theorem ramp_eq_one {a b t : ℝ} (hab : a < b) (h : b ≤ t) : ramp a b t = 1 := by
  unfold ramp
  have : 1 ≤ (t - a) / (b - a) := by rw [one_le_div (by linarith)]; linarith
  rw [min_eq_left this]; simp

/-- A small neighbourhood of a point that is not an atom has small probability. -/
theorem exists_small_nhd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) (hat : ∀ x : ℝ, μ {p | Z p = x} = 0) (y₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, μ.real {p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)} < ε / 2 := by
  have : IsProbabilityMeasure (μ.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have h0 : μ.map Z {y₀} < ENNReal.ofReal (ε / 2) := by
    rw [Measure.map_apply hZ (measurableSet_singleton _)]
    exact (hat y₀).trans_lt (by simpa using hε)
  obtain ⟨U, hU, hUo, hUε⟩ := Set.exists_isOpen_lt_of_lt _ _ h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo y₀ (hU rfl)
  refine ⟨δ / 2, by positivity, ?_⟩
  have h1 : μ {p | Z p ∈ Set.Icc (y₀ - δ / 2) (y₀ + δ / 2)} < ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt ?_ hUε
    rw [Measure.map_apply hZ hUo.measurableSet]
    refine measure_mono fun p hp => hball ?_
    have hp : Z p ∈ Set.Icc (y₀ - δ / 2) (y₀ + δ / 2) := hp
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.1, hp.2]
  rw [Measure.real]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt h1)).1 h1

/-- The distribution function of a variable without atoms is continuous. -/
theorem tendsto_realCdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) (hat : ∀ x : ℝ, μ {p | Z p = x} = 0) {l : Filter ℕ}
    {y : ℕ → ℝ} {y₀ : ℝ} (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => μ.real {p | Z p < y n}) l (𝓝 (μ.real {p | Z p < y₀})) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := exists_small_nhd hZ hat y₀ hε
  filter_upwards [Metric.tendsto_nhds.1 hy δ hδ] with n hn
  rw [Real.dist_eq, abs_lt] at hn ⊢
  have h1 : μ.real {p | Z p < y n} ≤ μ.real {p | Z p < y₀} +
      μ.real {p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)} := by
    refine le_trans (measureReal_mono fun p hp => ?_) (measureReal_union_le _ _)
    have hp : Z p < y n := hp
    by_cases h : Z p < y₀
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, by linarith [hn.2]⟩
  have h2 : μ.real {p | Z p < y₀} ≤ μ.real {p | Z p < y n} +
      μ.real {p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)} := by
    refine le_trans (measureReal_mono fun p hp => ?_) (measureReal_union_le _ _)
    have hp : Z p < y₀ := hp
    by_cases h : Z p < y n
    · exact Or.inl h
    · exact Or.inr ⟨by linarith [hn.1], by linarith⟩
  constructor <;> linarith

section

variable {l : Filter ℕ} {ι : ℕ → Type} [∀ n, Fintype (ι n)] {c I : ∀ n, ι n → ℝ}
  (hc : ∀ n i, 0 ≤ c n i) (hI : ∀ n i, 0 ≤ I n i)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
  (hZ : Measurable Z) (hZ0 : ∀ᵐ p ∂μ, 0 ≤ Z p)
  (hm : ∀ m : ℕ, Tendsto (fun n => ∑ i, c n i * Real.exp (-(m * I n i))) l
    (𝓝 (∫ p, Real.exp (-(m * Z p)) ∂μ)))
include hc hI hZ hZ0 hm

/-- Convergence for continuous functions of `e^{-I}`. -/
theorem tendsto_test {G : ℝ → ℝ} (hG : Continuous G) :
    Tendsto (fun n => ∑ i, c n i * G (Real.exp (-I n i))) l
      (𝓝 (∫ p, G (Real.exp (-Z p)) ∂μ)) := by
  have hexp : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hint : ∀ F : ℝ → ℝ, Continuous F → Integrable (fun p => F (Real.exp (-Z p))) μ := by
    intro F hF
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      hF.continuousOn
    refine Integrable.of_bound (hF.measurable.comp hZ.neg.exp).aestronglyMeasurable B ?_
    filter_upwards [hZ0] with p hp using hB _ (hexp _ hp)
  have hpoly : ∀ P : Polynomial ℝ, Tendsto (fun n => ∑ i, c n i * P.eval (Real.exp (-I n i))) l
      (𝓝 (∫ p, P.eval (Real.exp (-Z p)) ∂μ)) := by
    intro P
    have e1 : ∀ n, ∑ i, c n i * P.eval (Real.exp (-I n i)) =
        ∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m * ∑ i, c n i * Real.exp (-(m * I n i)) := by
      intro n
      simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.exp_nat_mul, mul_neg]; ring
    have e2 : ∫ p, P.eval (Real.exp (-Z p)) ∂μ = ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * ∫ p, Real.exp (-(m * Z p)) ∂μ := by
      simp only [Polynomial.eval_eq_sum_range]
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [integral_const_mul]
        simp only [← Real.exp_nat_mul, mul_neg]
      · intro m _
        exact (hint (fun t => t ^ m) (by fun_prop)).const_mul _
    simp only [e1, e2]
    exact tendsto_finsetSum _ fun m _ => (hm m).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 G hG.continuousOn (ε / 8)
    (by positivity)
  have hmass : ∀ᶠ n in l, ∑ i, c n i < 2 := by
    have := hm 0
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, integral_const,
      probReal_univ, one_smul] at this
    exact this.eventually_lt_const (by norm_num)
  filter_upwards [hmass, (Metric.tendsto_nhds.1 (hpoly P)) (ε / 4) (by positivity)] with n h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 : |∑ i, c n i * G (Real.exp (-I n i)) - ∑ i, c n i * P.eval (Real.exp (-I n i))| ≤
      ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, c n i * (ε / 8) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hc n i), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hP _ (hexp _ (hI n i))).le (hc n i)
      _ = (∑ i, c n i) * (ε / 8) := by rw [Finset.sum_mul]
      _ ≤ _ := by nlinarith
  have h4 : |∫ p, P.eval (Real.exp (-Z p)) ∂μ - ∫ p, G (Real.exp (-Z p)) ∂μ| ≤ ε / 8 := by
    rw [← integral_sub (hint _ P.continuous) (hint _ hG), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε / 8) ?_).trans (by simp)
    filter_upwards [hZ0] with p hp using (hP _ (hexp _ hp)).le
  rw [abs_le] at h3 h4
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- If the thresholds `y n` tend to a real number `y₀`, the total weight of the sample values below `y n`
tends to `P(Z < y₀)`. -/
theorem tendsto_cdf (hat : ∀ x : ℝ, μ {p | Z p = x} = 0) {y : ℕ → ℝ} {y₀ : ℝ}
    (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => ∑ i, c n i * if I n i < y n then 1 else 0) l
      (𝓝 (μ.real {p | Z p < y₀})) := by
  have hint : ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      Integrable (fun p => F (Real.exp (-Z p))) μ := by
    intro F hF h0 h1
    refine Integrable.of_bound (hF.measurable.comp hZ.neg.exp).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h1 _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_nhd hZ hat y₀ hε
  have hE : ∀ {s t : ℝ}, s < t → Real.exp (-t) < Real.exp (-s) := fun h =>
    Real.exp_lt_exp.2 (by linarith)
  have hE' : ∀ {s t : ℝ}, s ≤ t → Real.exp (-t) ≤ Real.exp (-s) := fun h =>
    Real.exp_le_exp.2 (by linarith)
  have hab := hE (show y₀ + δ / 2 < y₀ + δ by linarith)
  have hab' := hE (show y₀ - δ < y₀ - δ / 2 by linarith)
  set F := ramp (Real.exp (-(y₀ + δ))) (Real.exp (-(y₀ + δ / 2))) with hF
  set F' := ramp (Real.exp (-(y₀ - δ / 2))) (Real.exp (-(y₀ - δ))) with hF'
  have hiF := hint F (continuous_ramp _ _) (ramp_nonneg _ _) (ramp_le_one _ _)
  have hiF' := hint F' (continuous_ramp _ _) (ramp_nonneg _ _) (ramp_le_one _ _)
  have hms : ∀ s : Set ℝ, MeasurableSet s → MeasurableSet {p | Z p ∈ s} := fun s hs => hZ hs
  have hmA : MeasurableSet {p | Z p < y₀} := hms _ measurableSet_Iio
  have hmB : MeasurableSet {p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)} := hms _ measurableSet_Icc
  have hup : ∫ p, F (Real.exp (-Z p)) ∂μ ≤ μ.real {p | Z p < y₀} +
      μ.real {p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)} := by
    have h1 : ∫ p, F (Real.exp (-Z p)) ∂μ ≤ ∫ p, (({p | Z p < y₀}.indicator (fun _ => (1 : ℝ)) p) +
        ({p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)}.indicator (fun _ => (1 : ℝ)) p)) ∂μ := by
      refine integral_mono hiF (((integrable_const _).indicator (hmA)).add
        ((integrable_const _).indicator (hmB))) fun p => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc]
      by_cases h : Z p < y₀
      · have := ramp_le_one (Real.exp (-(y₀ + δ))) (Real.exp (-(y₀ + δ / 2))) (Real.exp (-Z p))
        rw [ite_eq_left h]
        split_ifs <;> linarith
      · push Not at h
        by_cases h2 : Z p ≤ y₀ + δ
        · have := ramp_le_one (Real.exp (-(y₀ + δ))) (Real.exp (-(y₀ + δ / 2))) (Real.exp (-Z p))
          rw [ite_eq_right (not_lt.2 h), ite_eq_left ⟨by linarith, h2⟩]; linarith
        · push Not at h2
          rw [hF, ramp_eq_zero hab (hE' h2.le)]
          split_ifs <;> norm_num
    refine h1.trans (le_of_eq ?_)
    rw [integral_add ((integrable_const _).indicator (hmA))
      ((integrable_const _).indicator (hmB)),
      integral_indicator_const _ (hmA),
      integral_indicator_const _ (hmB)]
    simp
  have hlo : μ.real {p | Z p < y₀} ≤ ∫ p, F' (Real.exp (-Z p)) ∂μ +
      μ.real {p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)} := by
    have h1 : ∫ p, ({p | Z p < y₀}.indicator (fun _ => (1 : ℝ)) p) ∂μ ≤
        ∫ p, (F' (Real.exp (-Z p)) +
        ({p | Z p ∈ Set.Icc (y₀ - δ) (y₀ + δ)}.indicator (fun _ => (1 : ℝ)) p)) ∂μ := by
      refine integral_mono ((integrable_const _).indicator (hmA)) (hiF'.add
        ((integrable_const _).indicator (hmB))) fun p => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc]
      have h0 := ramp_nonneg (Real.exp (-(y₀ - δ / 2))) (Real.exp (-(y₀ - δ))) (Real.exp (-Z p))
      by_cases h : Z p < y₀
      · rw [ite_eq_left h]
        by_cases h2 : y₀ - δ ≤ Z p
        · rw [ite_eq_left ⟨h2, by linarith⟩]; linarith
        · push Not at h2
          rw [hF', ramp_eq_one hab' (hE' h2.le)]
          split_ifs <;> norm_num
      · rw [ite_eq_right h]
        split_ifs <;> linarith
    rw [integral_add hiF' ((integrable_const _).indicator (hmB)),
      integral_indicator_const _ (hmA),
      integral_indicator_const _ (hmB)] at h1
    simpa using h1
  have hT := tendsto_test hc hI hZ hZ0 hm (continuous_ramp (Real.exp (-(y₀ + δ)))
    (Real.exp (-(y₀ + δ / 2))))
  have hT' := tendsto_test hc hI hZ hZ0 hm (continuous_ramp (Real.exp (-(y₀ - δ / 2)))
    (Real.exp (-(y₀ - δ))))
  rw [← hF] at hT
  rw [← hF'] at hT'
  filter_upwards [hT.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε)),
    hT'.eventually_const_lt (sub_lt_self _ (half_pos hε)),
    hy.eventually_lt_const (show y₀ < y₀ + δ / 2 by linarith),
    hy.eventually_const_lt (show y₀ - δ / 2 < y₀ by linarith)] with n h1 h2 h3 h4
  have h5 : ∑ i, c n i * (if I n i < y n then 1 else 0) ≤ ∑ i, c n i * F (Real.exp (-I n i)) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc n i)
    split_ifs with h
    · rw [hF, ramp_eq_one hab (hE' (by linarith))]
    · exact ramp_nonneg _ _ _
  have h6 : ∑ i, c n i * F' (Real.exp (-I n i)) ≤ ∑ i, c n i * (if I n i < y n then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc n i)
    split_ifs with h
    · exact ramp_le_one _ _ _
    · rw [hF', ramp_eq_zero hab' (hE' (by linarith))]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end LumpSumPeriodicCorrectionNeverConstant
