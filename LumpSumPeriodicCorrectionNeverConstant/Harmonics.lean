/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.PerIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The harmonics of `H_u` and of `Per`

Let `u > 1`. The function `H_u` is the expectation of the sawtooth `⌈s⌉ - s` shifted by `log_u Z`, minus
the constant `E log_u Z`. The constant changes only the Fourier coefficient with index `0`. The
coefficients of `Per` with nonzero index are obtained from the exponential average by exchanging the
integrals.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology
open scoped Real

/-- The character `e^{-2πims}`. -/
noncomputable def chr (m : ℤ) (s : ℝ) : ℂ := Complex.exp (-(2 * π * Complex.I * m * s))

theorem chr_eq (m : ℤ) (s : ℝ) : chr m s = Complex.exp ((-(2 * π * m * s) : ℝ) * Complex.I) := by
  unfold chr; congr 1; push_cast; ring

theorem norm_chr (m : ℤ) (s : ℝ) : ‖chr m s‖ = 1 := by
  rw [chr_eq, Complex.norm_exp_ofReal_mul_I]

theorem chr_add (m : ℤ) (s t : ℝ) : chr m (s + t) = chr m s * chr m t := by
  unfold chr; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem chr_neg (m : ℤ) (s : ℝ) : chr m (-s) = chr (-m) s := by
  unfold chr; congr 1; push_cast; ring

theorem chr_one (m : ℤ) : chr m 1 = 1 := by
  unfold chr
  rw [show -(2 * π * Complex.I * m * ((1 : ℝ) : ℂ)) = ((-m : ℤ) : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem chr_periodic (m : ℤ) : Function.Periodic (chr m) 1 := fun s => by
  rw [chr_add, chr_one, mul_one]

theorem continuous_chr (m : ℤ) : Continuous (chr m) := by unfold chr; fun_prop

theorem harmonic_eq (u : ℝ) (m : ℤ) :
    harmonic u m = ∫ s in (0 : ℝ)..1, (correction u s : ℂ) * chr m s := rfl

theorem two_pi_I_ne {m : ℤ} (hm : m ≠ 0) : (2 * π * Complex.I * m : ℂ) ≠ 0 := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  simp [Real.pi_ne_zero, this]

theorem hasDerivAt_chr (m : ℤ) (s : ℝ) :
    HasDerivAt (chr m) (chr m s * -(2 * π * Complex.I * m)) s := by
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have := ((hs.const_mul (2 * π * Complex.I * m : ℂ)).neg).cexp
  rw [mul_one] at this
  exact this

theorem integral_chr {m : ℤ} (hm : m ≠ 0) : ∫ s in (0 : ℝ)..1, chr m s = 0 := by
  have hc := two_pi_I_ne hm
  have h : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => chr m s / -(2 * π * Complex.I * m)) (chr m s) s := fun s _ => by
    refine ((hasDerivAt_chr m s).div_const _).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_chr m).intervalIntegrable _ _)]
  have := chr_periodic m 0
  rw [zero_add] at this
  rw [this, sub_self]

/-- The Fourier coefficients of the sawtooth `1 - s` on `[0, 1]`. -/
theorem integral_sawtooth {m : ℤ} (hm : m ≠ 0) :
    ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * chr m s = 1 / (2 * π * Complex.I * m) := by
  have hc := two_pi_I_ne hm
  set c : ℂ := 2 * π * Complex.I * m with hcdef
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => -((1 - (s : ℂ)) / c) * chr m s + chr m s / c ^ 2)
      ((1 - (s : ℂ)) * chr m s) s := by
    intro s _
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have he := hasDerivAt_chr m s
    rw [← hcdef] at he
    have hl : HasDerivAt (fun s : ℝ => -((1 - (s : ℂ)) / c)) (-((0 - 1) / c)) s :=
      (((hasDerivAt_const s (1 : ℂ)).sub hs).div_const c).neg
    refine ((hl.mul he).add (he.div_const (c ^ 2))).congr_deriv ?_
    field_simp
    ring
  have hcont := continuous_chr m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have e0 : chr m 0 = 1 := by simp [chr]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, chr_one, e0]
  ring

/-- The sawtooth `⌈s⌉ - s`. -/
noncomputable def saw (s : ℝ) : ℝ := ⌈s⌉ - s

theorem saw_periodic : Function.Periodic saw 1 := fun s => by
  unfold saw; rw [Int.ceil_add_one]; push_cast; ring

theorem measurable_saw : Measurable saw :=
  ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp Int.measurable_ceil).sub measurable_id

theorem saw_bound (s : ℝ) : |saw s| ≤ 1 := by
  have h1 := Int.le_ceil s
  have h2 := Int.ceil_lt_add_one s
  unfold saw; rw [abs_le]; constructor <;> linarith

theorem integral_saw {m : ℤ} (hm : m ≠ 0) :
    ∫ s in (0 : ℝ)..1, (saw s : ℂ) * chr m s = 1 / (2 * π * Complex.I * m) := by
  rw [← integral_sawtooth hm, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have h : ⌈s⌉ = 1 := by rw [Int.ceil_eq_iff]; push_cast; exact ⟨by linarith [hs.1], hs.2⟩
  simp only [saw, h]; push_cast; rfl

/-- A shift multiplies the Fourier coefficient of a `1`-periodic function by a character. -/
theorem integral_shift {f : ℝ → ℂ} (hf : Function.Periodic f 1) (m : ℤ) (z : ℝ) :
    ∫ s in (0 : ℝ)..1, f (s - z) * chr m s = chr m z * ∫ s in (0 : ℝ)..1, f s * chr m s := by
  have e : ∀ s, f (s - z) * chr m s = chr m z * (f (s - z) * chr m (s - z)) := fun s => by
    have : chr m s = chr m (s - z) * chr m z := by rw [← chr_add, sub_add_cancel]
    rw [this]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun s => f s * chr m s)]
  have hp : Function.Periodic (fun s => f s * chr m s) 1 := fun s => by
    simp only [hf s, chr_periodic m s]
  have := hp.intervalIntegral_add_eq (0 - z) 0
  rw [show 0 - z + 1 = 1 - z by ring, zero_add] at this
  rw [this]

/-- For a `1`-periodic `f`, the Fourier coefficient at `m` of `w ↦ f (z - w)` is `chr m z` times the
coefficient of `f` at `-m`. -/
theorem integral_reflect {f : ℝ → ℂ} (hf : Function.Periodic f 1) (m : ℤ) (z : ℝ) :
    ∫ w in (0 : ℝ)..1, f (z - w) * chr m w =
      chr m z * ∫ s in (0 : ℝ)..1, f s * chr (-m) s := by
  have e : ∀ w, f (z - w) * chr m w = chr m z * (f (z - w) * chr (-m) (z - w)) := fun w => by
    have : chr m w = chr (-m) (z - w) * chr m z := by
      rw [← chr_neg, ← chr_add]; congr 1; ring
    rw [this]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s => f s * chr (-m) s)]
  have hp : Function.Periodic (fun s => f s * chr (-m) s) 1 := fun s => by
    simp only [hf s, chr_periodic (-m) s]
  have := hp.intervalIntegral_add_eq (z - 1) 0
  rw [show z - 1 + 1 = z by ring, zero_add] at this
  rw [sub_zero, this]

/-- `e^{-2πim log_u t} = t^{-iθ_m}`. -/
theorem chr_logb (u : ℝ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    chr m (Real.logb u t) = (t : ℂ) ^ (-(Complex.I * theta u m)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le]
  unfold chr theta Real.logb
  congr 1; push_cast; ring

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem harmonic_eq_moment {m : ℤ} (hm : m ≠ 0) :
    harmonic u m = (∫ p, chr m (logVar u p) ∂pairLaw) / (2 * π * Complex.I * m) := by
  set μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1) with hμ
  set f : ℝ → ((ℕ → unitInterval) × (ℕ → unitInterval)) → ℂ := fun s p =>
    ((saw (s - logVar u p) - logVar u p : ℝ) : ℂ) * chr m s with hf
  have hfi : Integrable (Function.uncurry f) (μ.prod pairLaw) := by
    have hb : Integrable (fun q : ℝ × ((ℕ → unitInterval) × (ℕ → unitInterval)) =>
        1 + logVar u q.2) (μ.prod pairLaw) :=
      (integrable_const _).add ((integrable_logVar hu).comp_snd μ)
    refine Integrable.mono' hb ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable fun q : ℝ × ((ℕ → unitInterval) × (ℕ → unitInterval)) =>
          logVar u q.2 := (measurable_logVar hu).comp measurable_snd
      exact (Complex.measurable_ofReal.comp
        ((measurable_saw.comp (measurable_fst.sub h1)).sub h1)).mul
          ((continuous_chr m).measurable.comp measurable_fst)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_logVar_pos hu)] with q hq
      simp only [Function.uncurry, hf, norm_mul, norm_chr, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := abs_le.1 (saw_bound (q.1 - logVar u q.2))
      have h3 : 0 ≤ saw (q.1 - logVar u q.2) := by
        unfold saw; linarith [Int.le_ceil (q.1 - logVar u q.2)]
      have hq : 0 < logVar u q.2 := hq
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hswap := integral_integral_swap hfi
  have hc := two_pi_I_ne hm
  have hL : ∀ s, ∫ p, f s p ∂pairLaw = (correction u s : ℂ) * chr m s := by
    intro s
    simp only [hf]
    rw [integral_mul_const, integral_complex_ofReal]
    congr 2
    have e : ∀ p, saw (s - logVar u p) - logVar u p = ⌈s - logVar u p⌉ - s := fun p => by
      unfold saw; ring
    simp only [e]
    rw [integral_sub (integrable_ceil hu s) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hR : ∀ p, ∫ s, f s p ∂μ = chr m (logVar u p) * (1 / (2 * π * Complex.I * m)) := by
    intro p
    rw [hμ, ← intervalIntegral.integral_of_le zero_le_one, ← integral_saw hm,
      ← integral_shift (f := fun s => (saw s : ℂ)) (fun s => by simp only [saw_periodic s])]
    have hii : ∀ g : ℝ → ℝ, Measurable g → (∀ s, |g s| ≤ 1) →
        IntervalIntegrable (fun s => (g s : ℂ) * chr m s) volume 0 1 := by
      intro g hg hb
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.of_bound ((Complex.measurable_ofReal.comp hg).mul
        (continuous_chr m).measurable).aestronglyMeasurable 1 (Eventually.of_forall fun s => ?_)
      rw [norm_mul, norm_chr, mul_one, Complex.norm_real]; exact hb s
    have e : ∀ s, f s p = (saw (s - logVar u p) : ℂ) * chr m s - (logVar u p : ℂ) * chr m s :=
      fun s => by simp only [hf]; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_sub (hii (fun s => saw (s - logVar u p))
      (measurable_saw.comp (measurable_id.sub_const _)) fun s => saw_bound _)
      (((continuous_chr m).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, integral_chr hm, mul_zero, sub_zero]
  simp only [hL, hR] at hswap
  rw [harmonic_eq, intervalIntegral.integral_of_le zero_le_one, hswap, integral_mul_const]
  ring

/-- The mean of the sawtooth over any period is `1/2`. -/
theorem integral_saw_shift (z : ℝ) : ∫ s in (0 : ℝ)..1, saw (s - z) = 1 / 2 := by
  rw [intervalIntegral.integral_comp_sub_right saw]
  have h := saw_periodic.intervalIntegral_add_eq (0 - z) 0
  rw [show 0 - z + 1 = 1 - z by ring, zero_add] at h
  rw [h]
  have e : ∫ s in (0 : ℝ)..1, saw s = ∫ s in (0 : ℝ)..1, (1 - s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h : ⌈s⌉ = 1 := by rw [Int.ceil_eq_iff]; push_cast; exact ⟨by linarith [hs.1], hs.2⟩
    simp only [saw, h]; push_cast; rfl
  rw [e, intervalIntegral.integral_sub (by simp) (by simp), integral_id]
  norm_num

/-- The mean of `H_u` over a period is `1/2 - E log_u Z`. -/
theorem integral_correction :
    ∫ s in (0 : ℝ)..1, correction u s = 1 / 2 - ∫ p, logVar u p ∂pairLaw := by
  set μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1) with hμ
  have hfi : Integrable (Function.uncurry fun (s : ℝ)
      (p : (ℕ → unitInterval) × (ℕ → unitInterval)) => saw (s - logVar u p)) (μ.prod pairLaw) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (Eventually.of_forall fun q => saw_bound _)
    exact measurable_saw.comp (measurable_fst.sub ((measurable_logVar hu).comp measurable_snd))
  have hswap := integral_integral_swap hfi
  have hL : ∀ s, ∫ p, saw (s - logVar u p) ∂pairLaw =
      correction u s + ∫ p, logVar u p ∂pairLaw := by
    intro s
    have e : ∀ p, saw (s - logVar u p) = ⌈s - logVar u p⌉ - (s - logVar u p) := fun p => rfl
    have hi : Integrable (fun p => s - logVar u p) pairLaw :=
      (integrable_const _).sub (integrable_logVar hu)
    simp only [e]
    rw [integral_sub (integrable_ceil hu s) hi,
      integral_sub (integrable_const _) (integrable_logVar hu)]
    simp only [integral_const, probReal_univ, one_smul]
    change _ = (∫ p, (⌈s - logVar u p⌉ : ℝ) ∂pairLaw - s) + _
    ring
  have hR : ∀ p, ∫ s, saw (s - logVar u p) ∂μ = 1 / 2 := fun p => by
    rw [hμ, ← intervalIntegral.integral_of_le zero_le_one, integral_saw_shift hu]
  simp only [hL, hR] at hswap
  rw [hμ, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_add
    ((continuous_correction hu).intervalIntegrable _ _) (by simp)] at hswap
  simp only [intervalIntegral.integral_const, integral_const, probReal_univ, one_smul, sub_zero]
    at hswap
  linarith

theorem per_harmonic_eq {m : ℤ} (hm : m ≠ 0) :
    ∫ w in (0 : ℝ)..1, (perR u (u ^ w) : ℂ) * chr m w =
      Complex.Gamma (1 - Complex.I * theta u m) * harmonic u (-m) := by
  have hu0 : 0 < u := by linarith
  set μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1) with hμ
  obtain ⟨C, hC⟩ := (correction_regular u hu).2.1
  set f : ℝ → ℝ → ℂ := fun w t =>
    ((correction u (Real.logb u t - w) + Real.logb u t : ℝ) : ℂ) * chr m w with hf
  have hlm : Measurable (Real.logb u) := Real.measurable_log.div_const _
  have hfi : Integrable (Function.uncurry f) (μ.prod expLaw) := by
    have hb : Integrable (fun q : ℝ × ℝ => C + |Real.logb u q.2|) (μ.prod expLaw) :=
      (integrable_const _).add ((integrable_logb_expLaw u).abs.comp_snd μ)
    refine Integrable.mono' hb ?_ (Eventually.of_forall fun q => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable fun q : ℝ × ℝ => Real.logb u q.2 := hlm.comp measurable_snd
      exact (Complex.measurable_ofReal.comp
        (((continuous_correction hu).measurable.comp (h1.sub measurable_fst)).add h1)).mul
          ((continuous_chr m).measurable.comp measurable_fst)
    · simp only [Function.uncurry, hf, norm_mul, norm_chr, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hC _) le_rfl)
  have hswap := integral_integral_swap hfi
  have hL : ∀ w, ∫ t, f w t ∂expLaw = (perR u (u ^ w) : ℂ) * chr m w := by
    intro w
    simp only [hf]
    rw [integral_mul_const, integral_complex_ofReal, perR_eq_integral hu (Real.rpow_pos_of_pos hu0 w),
      Real.logb_rpow hu0 hu.ne']
  have hR : ∀ t, ∫ w, f w t ∂μ = chr m (Real.logb u t) * harmonic u (-m) := by
    intro t
    rw [hμ, ← intervalIntegral.integral_of_le zero_le_one, harmonic_eq,
      ← integral_reflect (f := fun s => (correction u s : ℂ))
        (fun s => by simp only [periodic_correction hu s])]
    have e : ∀ w, f w t = (correction u (Real.logb u t - w) : ℂ) * chr m w +
        (Real.logb u t : ℂ) * chr m w := fun w => by simp only [hf]; push_cast; ring
    have hcc := continuous_correction hu
    have hch := continuous_chr m
    simp only [e]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_chr hm, mul_zero, add_zero]
  simp only [hL, hR] at hswap
  rw [intervalIntegral.integral_of_le zero_le_one, hswap, integral_mul_const, integral_expLaw,
    Complex.Gamma_eq_integral (by simp), Complex.GammaIntegral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  rw [chr_logb u m ht, Complex.real_smul]
  congr 2; ring

end

/-- For `u > 1` and every nonzero integer `m`,
`∫_0^1 Per(u^w) e^{-2πimw} dw = Γ(1 - iθ_m) Ĥ_u(-m)` and `Ĥ_u(m) = E[Z^{-iθ_m}] / (2πim)`. -/
theorem per_harmonics (u : ℝ) (hu : 1 < u) (α β : ℂ → ℂ) (hα : IsAlpha u α)
    (hβ : IsBeta u α β) (m : ℤ) (hm : m ≠ 0) :
    ∫ w in (0 : ℝ)..1, per u α β (u ^ w) * Complex.exp (-(2 * π * Complex.I * m * w)) =
        Complex.Gamma (1 - Complex.I * theta u m) * harmonic u (-m) ∧
      harmonic u m = (∫ p, (limitVar u p : ℂ) ^ (-(Complex.I * theta u m)) ∂pairLaw) /
        (2 * π * Complex.I * m) := by
  refine ⟨?_, ?_⟩
  · rw [← per_harmonic_eq hu hm]
    simp only [per_eq hu hα hβ]
    rfl
  · rw [harmonic_eq_moment hu hm]
    congr 1
    refine integral_congr_ae ((ae_one_lt hu).mono fun p hp => ?_)
    have hp : 1 < limitVar u p := hp
    exact chr_logb u m (by linarith)

end LumpSumPeriodicCorrectionNeverConstant
