/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Harmonics
public import LumpSumPeriodicCorrectionNeverConstant.Sector
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Extension of `Per` from its Fourier series

Let `u > 1`. For every `b < π/2` the gamma factor gives an upper bound `K e^{-b|θ_m|}` for the moduli of
the Fourier coefficients of `w ↦ Per(u^w)`, with a constant `K` that depends on `b`. If those of `H_u`
also decayed exponentially, the Fourier series would extend `Per` to a sector of half opening
larger than `π/2`, which `no_extension` excludes.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology Set MeasureTheory
open scoped Real

/-! ### The gamma factor -/

/-- `|Γ(1 - iθ)|² = πθ / sinh(πθ)` for `θ ≠ 0`. -/
theorem norm_sq_Gamma {θ : ℝ} (hθ : θ ≠ 0) :
    ‖Complex.Gamma (1 - Complex.I * θ)‖ ^ 2 = π * θ / Real.sinh (π * θ) := by
  have hI : (Complex.I * θ : ℂ) ≠ 0 := by simp [hθ]
  have h1 := Complex.Gamma_mul_Gamma_one_sub (Complex.I * θ)
  have h2 := Complex.Gamma_add_one (Complex.I * θ) hI
  have hconj : Complex.Gamma (Complex.I * θ + 1) =
      (starRingEnd ℂ) (Complex.Gamma (1 - Complex.I * θ)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp; ring
  have h3 : ((‖Complex.Gamma (1 - Complex.I * θ)‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma (1 - Complex.I * θ) * Complex.Gamma (Complex.I * θ + 1) := by
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hs : Complex.sin (π * (Complex.I * θ)) = Complex.sinh (π * θ) * Complex.I := by
    rw [← Complex.sin_mul_I]; congr 1; ring
  have hsh : Real.sinh (π * θ) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hθ
  have hsh' : Complex.sinh (π * θ) ≠ 0 := by
    have : ((Real.sinh (π * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh
    simpa using this
  apply Complex.ofReal_injective
  rw [h3, h2, mul_comm (Complex.I * (θ : ℂ)), ← mul_assoc,
    mul_comm (Complex.Gamma (1 - Complex.I * θ)), h1, hs]
  push_cast
  field_simp

theorem norm_Gamma_le {θ : ℝ} (hθ : θ ≠ 0) : ‖Complex.Gamma (1 - Complex.I * θ)‖ ≤
    (1 + 2 * π * |θ|) * Real.exp (-(π / 2 * |θ|)) := by
  have hπ := Real.pi_pos
  have h1 := norm_sq_Gamma hθ
  set y := π * |θ| with hy
  have hy0 : 0 < y := mul_pos hπ (abs_pos.2 hθ)
  have e : π * θ / Real.sinh (π * θ) = y / Real.sinh y := by
    rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hy, h]
    · rw [hy, h, mul_neg, Real.sinh_neg, neg_div_neg_eq]
  rw [e] at h1
  have hsh : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy0
  have h2 : y / Real.sinh y ≤ (1 + 2 * y) * Real.exp (-y) := by
    rw [div_le_iff₀ hsh, Real.sinh_eq]
    have h3 := Real.add_one_le_exp (2 * y)
    have h4 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (2 * y) * (Real.exp (-y) * Real.exp (-y)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    have h6 : 0 < Real.exp (-y) * Real.exp (-y) := by positivity
    have h7 : (1 + 2 * y) * (Real.exp (-y) * Real.exp (-y)) ≤ 1 := by
      rw [← h5]; gcongr; linarith
    nlinarith
  have h8 : (Real.exp (-(π / 2 * |θ|))) ^ 2 = Real.exp (-y) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hy]; push_cast; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, mul_pow, h8]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [show 2 * π * |θ| = 2 * y by rw [hy]; ring]
  nlinarith

/-! ### Extension of a Fourier series with exponentially decaying coefficients -/

/-- The character `e^{iθ_m s}` in the logarithmic coordinate. -/
noncomputable def wave (u : ℝ) (m : ℤ) (s : ℂ) : ℂ := Complex.exp (Complex.I * theta u m * s)

theorem norm_wave (u : ℝ) (m : ℤ) (s : ℂ) : ‖wave u m s‖ = Real.exp (-(theta u m * s.im)) := by
  unfold wave
  rw [Complex.norm_exp]
  congr 1
  simp [mul_assoc]

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem abs_theta (m : ℤ) : |theta u m| = 2 * π / Real.log u * |(m : ℝ)| := by
  have hl : 0 < Real.log u := Real.log_pos hu
  have hπ := Real.pi_pos
  unfold theta
  rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by positivity : 0 < 2 * π)]
  ring

theorem theta_ne {m : ℤ} (hm : m ≠ 0) : theta u m ≠ 0 := by
  have hl : 0 < Real.log u := Real.log_pos hu
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  unfold theta; positivity

theorem summable_exp_theta {η : ℝ} (hη : 0 < η) :
    Summable fun m : ℤ => Real.exp (-(η * |theta u m|)) := by
  have hl : 0 < Real.log u := Real.log_pos hu
  have hπ := Real.pi_pos
  set c := η * (2 * π / Real.log u) with hc
  have hc0 : 0 < c := by positivity
  have h1 : Summable fun n : ℕ => Real.exp (-c) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  have e : ∀ m : ℤ, Real.exp (-(η * |theta u m|)) = Real.exp (-c) ^ m.natAbs := fun m => by
    rw [abs_theta hu, ← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs, hc]; congr 1; ring
  simp only [e]
  exact Summable.of_nat_of_neg (by simpa using h1) (by simpa using h1)

theorem wave_add_log (m : ℤ) (s : ℂ) : wave u m (s + Real.log u) = wave u m s := by
  have hl : (Real.log u : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hu).ne'
  unfold wave
  rw [mul_add, Complex.exp_add]
  have : Complex.I * (theta u m : ℂ) * (Real.log u : ℂ) = (m : ℂ) * (2 * π * Complex.I) := by
    unfold theta; push_cast; field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If the Fourier coefficients of `w ↦ Per(u^w)` are summable, its Fourier series evaluated at
`w = s / ln u` has the sum `Per(e^s)`, for every real `s`. -/
theorem perR_fourier_sum {c : ℤ → ℂ} (hc : ∀ m, c m =
      ∫ w in (0 : ℝ)..1, (perR u (u ^ w) : ℂ) * chr m w) (hs : Summable c) (s : ℝ) :
    HasSum (fun m => c m * wave u m s) (perR u (Real.exp s) : ℂ) := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  have hcont : Continuous fun w : ℝ => (perR u (u ^ w) : ℂ) := by
    refine Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun w => ?_)
    have hw : 0 < u ^ w := Real.rpow_pos_of_pos hu0 w
    exact ((continuousOn_perR hu).continuousAt (Ioi_mem_nhds hw)).comp
      (Real.continuous_const_rpow hu0.ne').continuousAt
  have hper : Function.Periodic (fun w : ℝ => (perR u (u ^ w) : ℂ)) 1 := fun w => by
    simp only
    rw [Real.rpow_add hu0, Real.rpow_one, mul_comm, perR_mul hu (Real.rpow_pos_of_pos hu0 w)]
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set f : C(AddCircle (1 : ℝ), ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hcont⟩ with hf
  have hfc : ∀ m, fourierCoeff f m = c m := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral f m 0, hc]
    simp only [div_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [hf, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul]
    rw [mul_comm]
    congr 1
    rw [fourier_coe_apply]
    unfold chr
    congr 1; push_cast; ring
  have hs' : Summable (fourierCoeff f) := by
    rwa [show fourierCoeff f = c from funext hfc]
  have h := has_pointwise_sum_fourier_series_of_summable hs' ((s / Real.log u : ℝ) : AddCircle (1 : ℝ))
  have e1 : f ((s / Real.log u : ℝ) : AddCircle (1 : ℝ)) = (perR u (Real.exp s) : ℂ) := by
    simp only [hf, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    congr 2
    rw [Real.rpow_def_of_pos hu0]
    congr 1; field_simp
  rw [e1] at h
  have e2 : (fun m => c m * wave u m s) = fun m => fourierCoeff f m •
      (fourier m : C(AddCircle (1 : ℝ), ℂ)) ((s / Real.log u : ℝ) : AddCircle (1 : ℝ)) := by
    funext m
    rw [hfc, smul_eq_mul, fourier_coe_apply]
    unfold wave theta
    congr 2
    push_cast
    ring
  rw [e2]
  exact h

/-- If the Fourier coefficients of `w ↦ Per(u^w)` have modulus at most `K e^{-b|θ_m|}` and `0 ≤ ω < b`,
its Fourier series evaluated at `w = s / ln u` extends `Per(e^s)` to a function of `s` that is
continuous on `|Im s| ≤ ω`, analytic in the interior and invariant under `s ↦ s + ln u`. -/
theorem exists_extension {c : ℤ → ℂ} (hc : ∀ m, c m =
      ∫ w in (0 : ℝ)..1, (perR u (u ^ w) : ℂ) * chr m w) {K b ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω < b)
    (hK : ∀ m, ‖c m‖ ≤ K * Real.exp (-(b * |theta u m|))) :
    ∃ P : ℂ → ℂ, ContinuousOn P {s | |s.im| ≤ ω} ∧ DifferentiableOn ℂ P {s | |s.im| < ω} ∧
      (∀ s, P (s + Real.log u) = P s) ∧ ∀ x : ℝ, P x = perR u (Real.exp x) := by
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hK 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hS := (summable_exp_theta hu (show 0 < b - ω by linarith)).mul_left K
  have hb : ∀ (m : ℤ) (s : ℂ), |s.im| ≤ ω →
      ‖c m * wave u m s‖ ≤ K * Real.exp (-((b - ω) * |theta u m|)) := by
    intro m s hs
    rw [norm_mul, norm_wave]
    have h1 : -(theta u m * s.im) ≤ ω * |theta u m| := by
      have h2 := neg_abs_le (theta u m * s.im)
      rw [abs_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left hs (abs_nonneg (theta u m))
      linarith
    calc _ ≤ K * Real.exp (-(b * |theta u m|)) * Real.exp (ω * |theta u m|) := by
          gcongr; exact hK m
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hw : ∀ m, Differentiable ℂ fun s => c m * wave u m s := fun m => by
    unfold wave; fun_prop
  have hopen : IsOpen {s : ℂ | |s.im| < ω} :=
    isOpen_lt (Complex.continuous_im.abs) continuous_const
  have hsum : Summable c :=
    Summable.of_norm_bounded ((summable_exp_theta hu (hω0.trans_lt hω)).mul_left K) hK
  refine ⟨fun s => ∑' m, c m * wave u m s, ?_, ?_, fun s => ?_, fun x => ?_⟩
  · exact continuousOn_tsum (fun m => (hw m).continuous.continuousOn) hS fun m s hs => hb m s hs
  · exact Complex.differentiableOn_tsum_of_summable_norm hS (fun m => (hw m).differentiableOn)
      hopen fun m s hs => hb m s (le_of_lt hs)
  · exact tsum_congr fun m => by rw [wave_add_log hu]
  · exact (perR_fourier_sum hu hc hsum x).tsum_eq

/-- If `|Ĥ_u(m)| ≤ C e^{-a|θ_m|}` for all `m ≠ 0`, the Fourier coefficients of `w ↦ Per(u^w)` are at most
`K e^{-b|θ_m|}` for every `b < π/2 + a`, with some `K`. -/
theorem coeff_bound {C a b : ℝ} (hb : b < π / 2 + a)
    (h : ∀ m : ℤ, m ≠ 0 → ‖harmonic u m‖ ≤ C * Real.exp (-(a * |theta u m|))) :
    ∃ K : ℝ, ∀ m : ℤ, ‖∫ w in (0 : ℝ)..1, (perR u (u ^ w) : ℂ) * chr m w‖ ≤
      K * Real.exp (-(b * |theta u m|)) := by
  have hπ := Real.pi_pos
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (h 1 one_ne_zero)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  obtain ⟨K, hK, hK'⟩ := pow_mul_exp_bound 1 (show 0 < π / 2 + a - b by linarith)
  set K₀ := ‖∫ w in (0 : ℝ)..1, (perR u (u ^ w) : ℂ) * chr 0 w‖ with hK₀
  refine ⟨K₀ + (1 + 2 * π) * K * C, fun m => ?_⟩
  have hR : 0 ≤ (1 + 2 * π) * K * C := by positivity
  rcases eq_or_ne m 0 with rfl | hm
  · have : theta u 0 = 0 := by simp [theta]
    rw [this]; simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    linarith
  · rw [per_harmonic_eq hu hm, norm_mul]
    have h1 := norm_Gamma_le (theta_ne hu hm)
    have h2 := h (-m) (neg_ne_zero.2 hm)
    have h3 : |theta u (-m)| = |theta u m| := by rw [abs_theta hu, abs_theta hu]; push_cast; simp
    rw [h3] at h2
    set t := |theta u m| with ht
    have ht0 : 0 ≤ t := abs_nonneg _
    have h4 := hK' t ht0
    rw [pow_one] at h4
    have h5 : 1 + 2 * π * t ≤ (1 + 2 * π) * (1 + t) := by nlinarith
    calc _ ≤ (1 + 2 * π * t) * Real.exp (-(π / 2 * t)) * (C * Real.exp (-(a * t))) := by gcongr
      _ ≤ (1 + 2 * π) * (1 + t) * Real.exp (-(π / 2 * t)) * (C * Real.exp (-(a * t))) := by gcongr
      _ = (1 + 2 * π) * C * ((1 + t) * Real.exp (-((π / 2 + a - b) * t))) *
            Real.exp (-(b * t)) := by
          have : Real.exp (-(π / 2 * t)) * Real.exp (-(a * t)) =
              Real.exp (-((π / 2 + a - b) * t)) * Real.exp (-(b * t)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination (1 + 2 * π) * (1 + t) * C * this
      _ ≤ (1 + 2 * π) * C * K * Real.exp (-(b * t)) := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : 0 ≤ K₀ := norm_nonneg _
          linarith

/-- Since `H_u` is real, the harmonics at `m` and `-m` have the same modulus. -/
theorem norm_harmonic_neg (m : ℤ) : ‖harmonic u (-m)‖ = ‖harmonic u m‖ := by
  have h : harmonic u (-m) = (starRingEnd ℂ) (harmonic u m) := by
    rw [harmonic_eq, harmonic_eq, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    congr 1
    rw [chr_eq, chr_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [h, Complex.norm_conj]

/-- The harmonics of `H_u` do not decay exponentially. -/
theorem no_exp_decay {C q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ m : ℕ, 1 ≤ m → ‖harmonic u m‖ ≤ C * q ^ m) : False := by
  have hπ := Real.pi_pos
  have hl : 0 < Real.log u := Real.log_pos hu
  -- a positive ratio
  set r := max q (1 / 2) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hq (by norm_num)
  have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
  set a := -Real.log r * Real.log u / (2 * π) with ha
  have ha0 : 0 < a := by
    have : 0 < -Real.log r := by linarith
    positivity
  have hdecay : ∀ m : ℤ, m ≠ 0 → ‖harmonic u m‖ ≤ |C| * Real.exp (-(a * |theta u m|)) := by
    intro m hm
    have h1 : ‖harmonic u m‖ = ‖harmonic u (m.natAbs : ℤ)‖ := by
      rcases Int.natAbs_eq m with e | e
      · rw [← e]
      · conv_lhs => rw [e]
        exact norm_harmonic_neg hu _
    have h2 := h m.natAbs (Int.natAbs_pos.2 hm)
    have h3 : Real.exp (-(a * |theta u m|)) = r ^ m.natAbs := by
      rw [← Real.exp_log (pow_pos hr0 m.natAbs), Real.log_pow, abs_theta hu, Nat.cast_natAbs,
        Int.cast_abs, ha]
      congr 1; field_simp
    rw [h1, h3]
    refine h2.trans ?_
    have h4 : q ^ m.natAbs ≤ r ^ m.natAbs := pow_le_pow_left₀ hq0 (le_max_left _ _) _
    have h5 : 0 ≤ q ^ m.natAbs := pow_nonneg hq0 _
    calc C * q ^ m.natAbs ≤ |C| * q ^ m.natAbs := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr
  set d := min (a / 2) (π / 2) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hd1 : d ≤ a / 2 := min_le_left _ _
  have hd2 : d ≤ π / 2 := min_le_right _ _
  obtain ⟨K, hK⟩ := coeff_bound hu (b := π / 2 + d) (by linarith) hdecay
  obtain ⟨P, hPc, hPd, hPp, hPr⟩ := exists_extension hu (fun m => rfl)
    (ω := π / 2 + d / 2) (by positivity) (by linarith) hK
  have hsub : Complex.im ⁻¹' Ioo 0 (π / 2 + d / 2) ⊆ {s | |s.im| < π / 2 + d / 2} := by
    intro s hs
    have hs : 0 < s.im ∧ s.im < π / 2 + d / 2 := hs
    change |s.im| < _
    rw [abs_of_pos hs.1]; exact hs.2
  refine no_extension hu (P := P) (ω := π / 2 + d / 2) (by linarith) (by linarith)
    ⟨hPd.mono hsub, ?_⟩ (fun s _ _ => hPp s) hPr
  rw [Complex.closure_preimage_im, closure_Ioo (by positivity)]
  refine hPc.mono fun s hs => ?_
  have hs : 0 ≤ s.im ∧ s.im ≤ π / 2 + d / 2 := hs
  change |s.im| ≤ _
  rw [abs_of_nonneg hs.1]; exact hs.2

/-- `Per` is a real-analytic function of `log x`. -/
theorem analytic_perR_exp : AnalyticOnNhd ℝ (fun s : ℝ => perR u (Real.exp s)) Set.univ := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := (correction_regular u hu).2.1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hH : ∀ m : ℤ, m ≠ 0 → ‖harmonic u m‖ ≤ C * Real.exp (-(0 * |theta u m|)) := by
    intro m _
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, harmonic_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s _ => ?_).trans
      (by simp)
    rw [norm_mul, norm_chr, mul_one, Complex.norm_real]; exact hC s
  obtain ⟨K, hK⟩ := coeff_bound hu (b := π / 4) (by linarith) hH
  obtain ⟨P, -, hPd, -, hPr⟩ := exists_extension hu (fun m => rfl)
    (ω := π / 8) (by positivity) (by linarith) hK
  intro x _
  have hopen : IsOpen {s : ℂ | |s.im| < π / 8} :=
    isOpen_lt (Complex.continuous_im.abs) continuous_const
  have h1 : AnalyticAt ℂ P (x : ℂ) :=
    hPd.analyticAt (hopen.mem_nhds (by simp [hπ]))
  have h2 := AnalyticAt.re_ofReal h1
  simpa only [hPr, Complex.ofReal_re] using h2

end

end LumpSumPeriodicCorrectionNeverConstant
