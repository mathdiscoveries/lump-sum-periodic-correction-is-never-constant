/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.AnalyticDecay
public import LumpSumPeriodicCorrectionNeverConstant.Asymptotic
public import LumpSumPeriodicCorrectionNeverConstant.Chain
public import LumpSumPeriodicCorrectionNeverConstant.Extension

/-!
# The main results

Let `u > 1`. The harmonics of `H_u` do not decay exponentially. So `H_u` is not constant, not a
trigonometric polynomial and not real-analytic, and the expansion transfers this to the win
probability.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology Set
open scoped Real

section

variable {u : ℝ} (hu : 1 < u)
include hu

/-- For `0 ≤ q < 1`, the moduli of the harmonics are not eventually bounded by `q^m`. -/
theorem no_eventual_decay {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ᶠ m : ℕ in atTop, ‖harmonic u m‖ ≤ q ^ m) : False := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 h
  set r := max q (1 / 2) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hq1 (by norm_num)
  refine no_exp_decay hu (C := 1 + ∑ m ∈ Finset.range m₀, ‖harmonic u m‖ / r ^ m) hr0.le hr1
    fun m _ => ?_
  have hrm : 0 < r ^ m := pow_pos hr0 m
  have hnn : ∀ k ∈ Finset.range m₀, 0 ≤ ‖harmonic u k‖ / r ^ k := fun k _ =>
    div_nonneg (norm_nonneg _) (pow_pos hr0 k).le
  rw [← div_le_iff₀ hrm]
  rcases lt_or_ge m m₀ with hm | hm
  · have := Finset.single_le_sum hnn (Finset.mem_range.2 hm)
    linarith
  · have h1 : ‖harmonic u m‖ / r ^ m ≤ 1 := by
      rw [div_le_one hrm]
      exact (hm₀ m hm).trans (pow_le_pow_left₀ hq0 (le_max_left _ _) m)
    have := Finset.sum_nonneg hnn
    linarith

theorem not_eventually_zero (h : ∀ᶠ m : ℕ in atTop, harmonic u m = 0) : False :=
  no_eventual_decay hu le_rfl zero_lt_one (h.mono fun m hm => by
    rw [hm, norm_zero]; positivity)

theorem limsup_le_one :
    limsup (fun m : ℕ => ‖harmonic u m‖ₑ ^ (1 / (m : ℝ))) atTop ≤ 1 := by
  obtain ⟨C, hC⟩ := (correction_regular u hu).2.1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb : ∀ m : ℤ, ‖harmonic u m‖ ≤ C + 1 := fun m => by
    rw [harmonic_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s _ => ?_).trans
      (by simp)
    rw [norm_mul, norm_chr, mul_one, Complex.norm_real]; exact hC s
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((C + 1) ^ (1 / (m : ℝ)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h1 := ((Real.continuous_const_rpow (show C + 1 ≠ 0 by linarith)).tendsto 0).comp h0
    rw [Real.rpow_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun m => ?_)
  rw [← ENNReal.ofReal_rpow_of_pos (by linarith)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (hb m)

theorem one_le_limsup :
    1 ≤ limsup (fun m : ℕ => ‖harmonic u m‖ₑ ^ (1 / (m : ℝ))) atTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hq : (q : ℝ) < 1 := by exact_mod_cast hq2
  refine no_eventual_decay hu q.coe_nonneg hq ?_
  filter_upwards [eventually_lt_of_limsup_lt hq1, eventually_ge_atTop 1] with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h1 := ENNReal.rpow_le_rpow hm.le (show (0 : ℝ) ≤ m by positivity)
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hm0, ENNReal.rpow_one, ENNReal.rpow_natCast,
    ← ENNReal.coe_pow, enorm_le_coe] at h1
  exact_mod_cast h1

/-- `H_u` is not constant, since otherwise all its Fourier coefficients of positive index would
vanish. -/
theorem not_constant : ¬ ∃ c : ℝ, ∀ s : ℝ, correction u s = c := by
  rintro ⟨c, hc⟩
  refine not_eventually_zero hu ((eventually_ge_atTop 1).mono fun m hm => ?_)
  rw [harmonic_eq]
  simp only [hc]
  rw [intervalIntegral.integral_const_mul, integral_chr (by omega), mul_zero]

theorem not_trig : ¬ ∃ (N : ℕ) (c : ℤ → ℂ), ∀ s : ℝ, (correction u s : ℂ) =
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * Complex.exp (2 * π * Complex.I * k * s) := by
  rintro ⟨N, c, hc⟩
  refine not_eventually_zero hu ((eventually_gt_atTop N).mono fun m hm => ?_)
  rw [harmonic_eq]
  have e : ∀ s : ℝ, (correction u s : ℂ) * chr m s =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * chr (m - k) s := fun s => by
    rw [hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
    congr 1
    unfold chr
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_finset_sum fun k _ =>
    (((continuous_chr _).intervalIntegrable _ _).const_mul _)]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [intervalIntegral.integral_const_mul, integral_chr (by omega), mul_zero]

theorem not_uniform : ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    pairLaw {p | Int.fract (Real.logb u (limitVar u p)) ≤ t} = ENNReal.ofReal t := by
  intro h
  have hm : Measurable fun p => Int.fract (logVar u p) := measurable_fract.comp (measurable_logVar hu)
  have hlaw : pairLaw.map (fun p => Int.fract (logVar u p)) =
      (volume : Measure ℝ).restrict (Set.Ioc 0 1) := by
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    have hpre : (fun p => Int.fract (logVar u p)) ⁻¹' Set.Iic a =
        {p | Int.fract (Real.logb u (limitVar u p)) ≤ a} := rfl
    rw [hpre]
    rcases lt_or_ge a 0 with ha | ha
    · have e1 : {p | Int.fract (Real.logb u (limitVar u p)) ≤ a} = ∅ := by
        ext p
        have := Int.fract_nonneg (Real.logb u (limitVar u p))
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        linarith
      have e2 : Set.Iic a ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, -⟩; linarith
      rw [e1, e2, measure_empty, measure_empty]
    · rcases le_total a 1 with ha1 | ha1
      · have e2 : Set.Iic a ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 a := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ha1⟩
        rw [h a ⟨ha, ha1⟩, e2, Real.volume_Ioc, sub_zero]
      · have e1 : {p | Int.fract (Real.logb u (limitVar u p)) ≤ a} = Set.univ := by
          ext p
          have := Int.fract_lt_one (Real.logb u (limitVar u p))
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          linarith
        have e2 : Set.Iic a ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 :=
          Set.inter_eq_right.2 fun x hx => hx.2.trans ha1
        rw [e1, e2, measure_univ, Real.volume_Ioc]; simp
  refine not_eventually_zero hu ((eventually_ge_atTop 1).mono fun m hm1 => ?_)
  have hm0 : (m : ℤ) ≠ 0 := by omega
  rw [harmonic_eq_moment hu hm0]
  have e : ∀ p, chr m (logVar u p) = chr m (Int.fract (logVar u p)) := fun p => by
    have := (chr_periodic m).sub_int_mul_eq (x := logVar u p) ⌊logVar u p⌋
    rw [mul_one] at this
    exact this.symm
  simp only [e]
  rw [← integral_map (φ := fun p => Int.fract (logVar u p)) (f := chr m) hm.aemeasurable
    (continuous_chr m).aestronglyMeasurable, hlaw, ← intervalIntegral.integral_of_le zero_le_one,
    integral_chr hm0, zero_div]

/-! ### Density of `log_u n` modulo `1` -/

/-- Every real number is the limit of `log_u n_j - j` along some integers `n_j → ∞`. -/
theorem exists_seq (s : ℝ) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    Tendsto (fun j : ℕ => Real.logb u (φ j) - j) atTop (𝓝 s) := by
  have hu0 : 0 < u := by linarith
  set y : ℕ → ℝ := fun j => u ^ (s + j) with hy
  have hy0 : ∀ j, 0 < y j := fun j => Real.rpow_pos_of_pos hu0 _
  have hyt : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun j : ℕ => u ^ s * u ^ j) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hu).const_mul_atTop (Real.rpow_pos_of_pos hu0 s)
    refine h0.congr fun j => ?_
    rw [hy]
    simp only
    rw [Real.rpow_add hu0, Real.rpow_natCast]
  refine ⟨fun j => ⌈y j⌉₊, tendsto_nat_ceil_atTop.comp hyt, ?_⟩
  have hratio : Tendsto (fun j => (⌈y j⌉₊ : ℝ) / y j) atTop (𝓝 1) :=
    (tendsto_nat_ceil_div_atTop).comp hyt
  have hlog : Tendsto (fun j => Real.logb u ((⌈y j⌉₊ : ℝ) / y j)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_const (Real.log u)
    rw [Real.log_one, zero_div] at this
    exact this
  have h := hlog.add_const s
  rw [zero_add] at h
  refine h.congr fun j => ?_
  have hc : (⌈y j⌉₊ : ℝ) ≠ 0 := ((hy0 j).trans_le (Nat.le_ceil _)).ne'
  rw [Real.logb_div hc (hy0 j).ne', Real.logb_rpow hu0 hu.ne']
  ring

omit hu in
/-- Along such integers a continuous `1`-periodic function of `log_u n` tends to its value. -/
theorem tendsto_periodic {G : ℝ → ℝ} (hG : Continuous G) (hp : Function.Periodic G 1) {s : ℝ}
    {φ : ℕ → ℕ} (h : Tendsto (fun j : ℕ => Real.logb u (φ j) - j) atTop (𝓝 s)) :
    Tendsto (fun j => G (Real.logb u (φ j))) atTop (𝓝 (G s)) := by
  refine ((hG.tendsto s).comp h).congr fun j => ?_
  have := hp.sub_nat_mul_eq (x := Real.logb u (φ j)) j
  rwa [mul_one] at this

/-- The expansion, with the terms in another order. -/
theorem tendsto_diff : Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n - Real.logb u n -
    correction u (Real.logb u n)) atTop (𝓝 0) :=
  (win_probability_expansion u hu).congr fun n => by ring

theorem tendsto_along {s : ℝ} : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    Tendsto (fun j => winProbAt u (φ j) (φ j) / centralWeight (φ j) - Real.logb u (φ j)) atTop
      (𝓝 (correction u s)) := by
  obtain ⟨φ, hφ, hs⟩ := exists_seq hu s
  refine ⟨φ, hφ, ?_⟩
  have h := ((tendsto_diff hu).comp hφ).add
    (tendsto_periodic (continuous_correction hu) (periodic_correction hu) hs)
  rw [zero_add] at h
  refine h.congr fun j => ?_
  simp only [Function.comp_apply]; ring

theorem no_limit : ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n -
    Real.logb u n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  refine not_constant hu ⟨L, fun s => ?_⟩
  obtain ⟨φ, hφ, hs⟩ := tendsto_along hu (s := s)
  exact tendsto_nhds_unique hs (hL.comp hφ)

end

/-- For every `u > 1`, `limsup_{m → +∞} |Ĥ_u(m)|^{1/m} = 1`. The limsup is taken in `[0, ∞]`. -/
theorem harmonic_limsup (u : ℝ) (hu : 1 < u) :
    limsup (fun m : ℕ => ‖harmonic u m‖ₑ ^ (1 / (m : ℝ))) atTop = 1 :=
  le_antisymm (limsup_le_one hu) (one_le_limsup hu)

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
  refine ⟨fun hfin => ?_, not_constant hu, not_trig hu, not_uniform hu⟩
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine not_eventually_zero hu ((eventually_gt_atTop B).mono fun m hm => ?_)
  by_contra hne
  exact absurd (hB (show m ∈ {m : ℕ | 0 < m ∧ harmonic u m ≠ 0} from ⟨by omega, hne⟩)) (by omega)

/-- For every `u > 1`, `H_u` is not a real-analytic function on the real line: there is a real point
at which it is not analytic. -/
theorem correction_not_analytic (u : ℝ) (hu : 1 < u) :
    ¬ AnalyticOnNhd ℝ (correction u) Set.univ := by
  intro h
  obtain ⟨C, q, hq0, hq1, hb⟩ := analytic_decay h (periodic_correction hu)
  exact no_exp_decay hu hq0 hq1 hb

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
  have hc := continuous_correction hu
  have hp := periodic_correction hu
  have hfr : ∀ s, correction u (Int.fract s) = correction u s := fun s => by
    have := hp.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at this
  refine ⟨?_, ?_, no_limit hu⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨g, hg, hgx⟩ := mapClusterPt_iff_ultrafilter.1 hx
      obtain ⟨θ, hθ, hθt⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun n : ℕ => Int.fract (Real.logb u n)) g (𝓝 θ) := by
        have h := isCompact_Icc.ultrafilter_le_nhds
          (g.map fun n : ℕ => Int.fract (Real.logb u n)) (s := Set.Icc (0 : ℝ) 1) (by
            rw [le_principal_iff]
            have h0 : ∀ᶠ n : ℕ in (g : Filter ℕ), Int.fract (Real.logb u n) ∈ Set.Icc (0 : ℝ) 1 :=
              Eventually.of_forall fun n => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
            exact h0)
        exact h
      refine ⟨θ, hθ, ?_⟩
      have h1 : Tendsto (fun n : ℕ => correction u (Real.logb u n)) g (𝓝 (correction u θ)) :=
        ((hc.tendsto θ).comp hθt).congr fun n => hfr _
      have h2 := hgx.sub ((tendsto_diff hu).mono_left hg)
      rw [sub_zero] at h2
      exact tendsto_nhds_unique h1 (h2.congr fun n => by ring)
    · rintro ⟨s, -, rfl⟩
      obtain ⟨φ, hφ, hs⟩ := tendsto_along hu (s := s)
      exact MapClusterPt.of_comp hφ hs.mapClusterPt
  · have himg := hc.continuousOn.image_Icc (zero_le_one (α := ℝ))
    refine ⟨_, _, ?_, himg⟩
    by_contra hle
    rw [not_lt] at hle
    refine not_constant hu ⟨sInf (correction u '' Set.Icc 0 1), fun s => ?_⟩
    have hmem : correction u s ∈ correction u '' Set.Icc 0 1 :=
      ⟨Int.fract s, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hfr s⟩
    rw [himg] at hmem
    exact le_antisymm (hmem.2.trans hle) hmem.1

/-- For `u > 1`, a continuous `1`-periodic function `T` with
`p_n / b_n = log_u n + T(log_u n) + o(1)` as `n → ∞` is equal to `H_u`. -/
theorem eq_correction {u : ℝ} (hu : 1 < u) {T : ℝ → ℝ} (hTc : Continuous T) (hTp : Function.Periodic T 1)
    (hTt : Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n - Real.logb u n
      - T (Real.logb u n)) atTop (𝓝 0)) : T = correction u := by
  funext s
  obtain ⟨φ, hφ, hs⟩ := exists_seq hu s
  have h1 := (((tendsto_diff hu).sub hTt).comp hφ)
  have h2 := (tendsto_periodic hTc hTp hs).sub
    (tendsto_periodic (continuous_correction hu) (periodic_correction hu) hs)
  rw [sub_zero] at h1
  have h3 := tendsto_nhds_unique h2 (h1.congr fun j => by simp only [Function.comp_apply]; ring)
  linarith

/-- For every `u > 1`, no real-analytic `1`-periodic function `T`, and in particular no constant,
satisfies `p_n / b_n = log_u n + T(log_u n) + o(1)` as `n → ∞` through the integers. -/
theorem no_analytic_periodic_function (u : ℝ) (hu : 1 < u) :
    ¬ ∃ T : ℝ → ℝ, AnalyticOnNhd ℝ T Set.univ ∧ Function.Periodic T 1 ∧
      Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n - Real.logb u n
        - T (Real.logb u n)) atTop (𝓝 0) := by
  rintro ⟨T, hT, hTp, hTt⟩
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun s => (hT s trivial).continuousAt
  have h : T = correction u := eq_correction hu hTc hTp hTt
  exact correction_not_analytic u hu (h ▸ hT)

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
  have hs : ∀ᶠ n : ℕ in atTop, centralWeight n = survProb n :=
    (eventually_ge_atTop 1).mono fun n hn => (survProb_eq_centralWeight n hn).symm
  refine ⟨correction u, continuous_correction hu, periodic_correction hu, not_constant hu,
    correction_not_analytic u hu, (tendsto_diff hu).congr' (hs.mono fun n hn => by rw [hn]), ?_⟩
  rintro ⟨L, hL⟩
  exact no_limit hu ⟨L, hL.congr' (hs.mono fun n hn => by simp only [hn])⟩

end LumpSumPeriodicCorrectionNeverConstant
