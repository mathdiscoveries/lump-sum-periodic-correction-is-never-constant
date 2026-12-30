/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Growth
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Algebra.Ring.Periodic

/-!
# `Per` has no periodic analytic extension past the imaginary axis

In the coordinate `s = log z` a sector is a horizontal strip. Let `u > 1` and `π/2 < ω < π`. Suppose that a
function is continuous on the strip `0 ≤ Im s ≤ ω`, analytic in its interior, invariant there under
`s ↦ s + ln u`, and equal to `Per(e^s)` for real `s`. By the theorem of Phragmén and Lindelöf the function
`psi` defined below then decays exponentially in `e^{Re s}` on `Im s = π/2`, `Re s ≥ 0`. There `|α(e^s)|` is
at most a constant times a power of `1 + e^{Re s}`, which contradicts the Wronskian identity.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology Set
open scoped Real

/-- A power times a decaying exponential is bounded on `[0, ∞)`. -/
theorem pow_mul_exp_bound (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ n * Real.exp (-(κ * t)) ≤ K := by
  refine ⟨(n.factorial : ℝ) / κ ^ n * Real.exp κ, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := κ * (1 + t)) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hk : 0 < κ ^ n := pow_pos hκ n
  rw [div_le_iff₀ hf, mul_pow] at h
  have e : Real.exp (κ * (1 + t)) * Real.exp (-(κ * t)) = Real.exp κ := by
    rw [← Real.exp_add]; congr 1; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  calc (1 + t) ^ n * Real.exp (-(κ * t)) * κ ^ n
      = κ ^ n * (1 + t) ^ n * Real.exp (-(κ * t)) := by ring
    _ ≤ Real.exp (κ * (1 + t)) * n.factorial * Real.exp (-(κ * t)) := by gcongr
    _ = n.factorial * (Real.exp (κ * (1 + t)) * Real.exp (-(κ * t))) := by ring
    _ = _ := by rw [e]

/-- The combination `(s/ln u) α(e^s) + β(e^s) - P(s) α(e^s)`. -/
noncomputable def psi (u : ℝ) (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  s / Real.log u * alphaFn u (Complex.exp s) + betaFn u (Complex.exp s) -
    P s * alphaFn u (Complex.exp s)

theorem exp_mul_abs_le (σ : ℝ) : Real.exp σ * |σ| ≤ (1 + Real.exp σ) ^ 2 := by
  have h0 := Real.exp_pos σ
  rcases le_total 0 σ with h | h
  · rw [abs_of_nonneg h]
    have := Real.add_one_le_exp σ
    nlinarith
  · rw [abs_of_nonpos h]
    have h1 := Real.add_one_le_exp (-σ)
    have h2 : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem exp_add_log (s : ℂ) : Complex.exp (s + Real.log u) = u * Complex.exp s := by
  have hu0 : 0 < u := by linarith
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hu0, mul_comm]

theorem psi_wronskian {P : ℂ → ℂ} {s : ℂ} (hP : P (s + Real.log u) = P s) :
    psi u P (s + Real.log u) * alphaFn u (Complex.exp s) -
      psi u P s * alphaFn u (Complex.exp (s + Real.log u)) = 1 := by
  have hl : (Real.log u : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hu).ne'
  have h := wronskian_eq_one u hu _ _ (isAlpha_alphaFn hu) (isBeta_betaFn hu) (Complex.exp s)
  unfold psi
  rw [hP, exp_add_log hu]
  field_simp
  linear_combination (Real.log u : ℂ) * h

/-- If `P(s) = Per(e^s)` for real `s`, then `|psi(σ)| ≤ C e^{-x}` for real `σ ≥ 0` and `x = e^σ`. -/
theorem psi_real_bound {P : ℂ → ℂ} (hP : ∀ x : ℝ, P x = perR u (Real.exp x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 ≤ σ → ‖psi u P σ‖ ≤ C * Real.exp (-Real.exp σ) := by
  have hu0 : 0 < u := by linarith
  have hr := inv_mem hu
  have hS : Summable fun k : ℕ => Real.exp (-(u ^ k * 1 - 1)) := by
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
      (((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (1 : ℝ)⁻¹).mul_left (Real.exp 1))
    rw [show -(u ^ k * 1 - 1) = 1 + -(u ^ k * 1) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_neg_pow_le hu one_pos k) (Real.exp_pos _).le
  refine ⟨∑' k : ℕ, Real.exp (-(u ^ k * 1 - 1)), tsum_nonneg fun k => (Real.exp_pos _).le,
    fun σ hσ => ?_⟩
  set x := Real.exp σ with hx
  have hx1 : 1 ≤ x := Real.one_le_exp hσ
  have hx0 : 0 < x := by linarith
  have ha := aR_pos hu hx0.le
  have e : psi u P σ = ((-(∑' k : ℕ, aR u x * lapZ u (u ^ k * x)) : ℝ) : ℂ) := by
    unfold psi
    rw [hP, ← Complex.ofReal_exp, ← hx, alphaFn_ofReal, betaFn_ofReal, tsum_mul_left]
    unfold perR quo Real.logb
    rw [hx, Real.log_exp, ← hx]
    have : (aR u x : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    field_simp
    ring
  have hterm : ∀ k : ℕ, aR u x * lapZ u (u ^ k * x) ≤
      Real.exp (-(u ^ k * 1 - 1)) * Real.exp (-x) := by
    intro k
    have hk : 1 ≤ u ^ k := one_le_pow₀ hu.le
    have hy : x ≤ u ^ k * x := le_mul_of_one_le_left hx0.le hk
    have hy0 : 0 ≤ u ^ k * x := hx0.le.trans hy
    have h1 := aR_mono hu hx0.le hy
    have h2 := exp_le_aR hu hy0
    have h3 := aR_pos hu hy0
    have h4 := Real.exp_pos (u ^ k * x)
    have h5 : aR u x * lapZ u (u ^ k * x) ≤ Real.exp (-(u ^ k * x)) := by
      unfold lapZ
      rw [Real.exp_neg, mul_one_div, ← one_div, div_le_div_iff₀ (mul_pos h3 (aR_pos hu (mul_nonneg hu0.le hy0))) h4, one_mul]
      exact mul_le_mul h1 h2 h4.le h3.le
    refine h5.trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (tsum_nonneg fun k =>
    mul_nonneg ha.le (lapZ_nonneg hu (mul_nonneg (pow_nonneg hu0.le k) hx0.le))), ← tsum_mul_right]
  exact ((summable_lapZ hu hx0).mul_left _).tsum_le_tsum hterm (hS.mul_right _)

/-- A periodic function that is continuous on the closed strip is bounded there. -/
theorem strip_bound {P : ℂ → ℂ} {ω : ℝ} (hd : ContinuousOn P (Complex.im ⁻¹' Icc 0 ω))
    (hper : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → P (s + Real.log u) = P s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → ‖P s‖ ≤ B := by
  have hl : 0 < Real.log u := Real.log_pos hu
  have hK : IsCompact (Icc 0 (Real.log u) ×ℂ Icc 0 ω) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hd.mono fun s hs => hs.2)
  refine ⟨max B 0, le_max_right _ _, fun s h0 h1 => ?_⟩
  have hp : Function.Periodic (fun x : ℝ => P (x + s.im * Complex.I)) (Real.log u) := by
    intro x
    have := hper (x + s.im * Complex.I) (by simpa using h0) (by simpa using h1)
    simp only
    rw [← this]; congr 1; push_cast; ring
  obtain ⟨y, hy, hy2⟩ := hp.exists_mem_Ico₀ hl s.re
  simp only [Complex.re_add_im] at hy2
  rw [hy2]
  refine (hB _ ?_).trans (le_max_left _ _)
  rw [Complex.mem_reProdIm]
  constructor
  · simpa using ⟨hy.1, hy.2.le⟩
  · simpa using ⟨h0, h1⟩

/-- Let `π/2 < ω < π`, and let `P` be continuous on the strip `0 ≤ Im s ≤ ω`, analytic in its interior,
invariant under `s ↦ s + ln u` and equal to `Per(e^s)` for real `s`. Then
`|psi(s)| ≤ C e^{-κ e^{Re s}}` for `Im s = π/2` and `Re s ≥ 0`, with some `κ > 0`. -/
theorem psi_decay {P : ℂ → ℂ} {ω : ℝ} (hω : π / 2 < ω) (hωπ : ω < π)
    (hd : DiffContOnCl ℂ P (Complex.im ⁻¹' Ioo 0 ω))
    (hper : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → P (s + Real.log u) = P s)
    (hreal : ∀ x : ℝ, P x = perR u (Real.exp x)) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ s : ℂ, s.im = π / 2 → 0 ≤ s.re →
      ‖psi u P s‖ ≤ C * Real.exp (-(κ * Real.exp s.re)) := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hcl : closure (Complex.im ⁻¹' Ioo 0 ω) = Complex.im ⁻¹' Icc 0 ω := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
  obtain ⟨B, hB0, hB⟩ := strip_bound hu (hcl ▸ hd.continuousOn) hper
  obtain ⟨C₁, hC₁, hψr⟩ := psi_real_bound hu hreal
  obtain ⟨M, p, l, hM, hl0, hg⟩ := growth_univ hu
  obtain ⟨M', p', hM', hg'⟩ := growth_left hu
  set γ := (ω - π / 2) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ < π / 2 := by rw [hγ]; linarith
  set κ := Real.sin γ with hκ
  have hκ0 : 0 < κ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hcos : Real.cos γ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hγ0
  set F : ℂ → ℂ := fun s => Complex.exp (Complex.exp (s - γ * Complex.I)) with hF
  set χ : ℂ → ℂ := fun s => psi u P s * (Complex.exp s * F s) with hχ
  have hnF : ∀ s : ℂ, ‖F s‖ = Real.exp (Real.exp s.re * Real.cos (s.im - γ)) := fun s => by
    simp only [hF]
    rw [Complex.norm_exp, Complex.exp_re]
    simp
  have hnχ : ∀ s : ℂ, ‖χ s‖ =
      ‖psi u P s‖ * (Real.exp s.re * Real.exp (Real.exp s.re * Real.cos (s.im - γ))) := fun s => by
    simp only [hχ]
    rw [norm_mul, norm_mul, hnF, Complex.norm_exp]
  -- the elementary bound for `psi`
  set K₁ := 5 / Real.log u + 1 + B with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hψ : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → ∀ G : ℝ, 0 ≤ G → ‖alphaFn u (Complex.exp s)‖ ≤ G →
      ‖betaFn u (Complex.exp s)‖ ≤ G →
      ‖psi u P s‖ * Real.exp s.re ≤ K₁ * (1 + Real.exp s.re) ^ 2 * G := by
    intro s h0 h1 G hG hA hBe
    have hX := Real.exp_pos s.re
    have hs : ‖s‖ ≤ |s.re| + 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [abs_of_nonneg h0]; linarith
    have h2 : ‖psi u P s‖ ≤ (‖s‖ / Real.log u + 1 + B) * G := by
      unfold psi
      have e1 : ‖s / (Real.log u : ℂ) * alphaFn u (Complex.exp s)‖ ≤ ‖s‖ / Real.log u * G := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
        gcongr
      have e2 : ‖P s * alphaFn u (Complex.exp s)‖ ≤ B * G := by
        rw [norm_mul]
        exact mul_le_mul (hB s h0 h1) hA (norm_nonneg _) hB0
      have e3 := norm_sub_le (s / (Real.log u : ℂ) * alphaFn u (Complex.exp s) +
        betaFn u (Complex.exp s)) (P s * alphaFn u (Complex.exp s))
      have e4 := norm_add_le (s / (Real.log u : ℂ) * alphaFn u (Complex.exp s))
        (betaFn u (Complex.exp s))
      linarith
    have h3 : Real.exp s.re * ‖s‖ ≤ 5 * (1 + Real.exp s.re) ^ 2 := by
      have := exp_mul_abs_le s.re
      nlinarith
    have h4 : Real.exp s.re * (‖s‖ / Real.log u + 1 + B) ≤ K₁ * (1 + Real.exp s.re) ^ 2 := by
      have h5 : Real.exp s.re * ‖s‖ / Real.log u ≤
          5 * (1 + Real.exp s.re) ^ 2 / Real.log u := by gcongr
      have h6 : Real.exp s.re * (1 + B) ≤ (1 + Real.exp s.re) ^ 2 * (1 + B) := by
        gcongr; nlinarith
      calc _ = Real.exp s.re * ‖s‖ / Real.log u + Real.exp s.re * (1 + B) := by ring
        _ ≤ 5 * (1 + Real.exp s.re) ^ 2 / Real.log u + (1 + Real.exp s.re) ^ 2 * (1 + B) := by
          linarith
        _ = _ := by rw [hK₁]; ring
    calc _ ≤ (‖s‖ / Real.log u + 1 + B) * G * Real.exp s.re := by gcongr
      _ = Real.exp s.re * (‖s‖ / Real.log u + 1 + B) * G := by ring
      _ ≤ _ := by gcongr
  have hnz : ∀ s : ℂ, ‖Complex.exp s‖ = Real.exp s.re := fun s => Complex.norm_exp s
  -- the bound everywhere in the strip
  have hglob : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → ‖χ s‖ ≤ K₁ * M * (1 + Real.exp s.re) ^ (p + 2) *
      Real.exp (l * (1 + Real.exp s.re)) * Real.exp (Real.exp s.re) := by
    intro s h0 h1
    have hX := Real.exp_pos s.re
    have h2 := hg (Complex.exp s)
    rw [hnz] at h2
    have h3 := hψ s h0 h1 _ (by positivity) h2.1 h2.2
    have h4 : Real.exp (Real.exp s.re * Real.cos (s.im - γ)) ≤ Real.exp (Real.exp s.re) :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hX.le (Real.cos_le_one _))
    rw [hnχ, ← mul_assoc]
    calc _ ≤ K₁ * (1 + Real.exp s.re) ^ 2 *
          (M * (1 + Real.exp s.re) ^ p * Real.exp (l * (1 + Real.exp s.re))) *
          Real.exp (Real.exp s.re) := by gcongr
      _ = _ := by rw [pow_add]; ring
  -- the bound on the lower boundary
  obtain ⟨K₂, hK₂, hK₂'⟩ := pow_mul_exp_bound 1 (show 0 < 1 - Real.cos γ by linarith)
  have hlow : ∀ s : ℂ, s.im = 0 → ‖χ s‖ ≤ C₁ * K₂ +
      K₁ * M * 2 ^ (p + 2) * Real.exp (l * 2) * Real.exp 1 := by
    intro s hs
    have hX := Real.exp_pos s.re
    have hrest : 0 ≤ K₁ * M * 2 ^ (p + 2) * Real.exp (l * 2) * Real.exp 1 := by positivity
    rcases le_total 0 s.re with h | h
    · have hsr : s = (s.re : ℂ) := by apply Complex.ext <;> simp [hs]
      have h1 := hψr s.re h
      rw [← hsr] at h1
      have h2 := hK₂' _ hX.le
      rw [hnχ, hs, zero_sub, Real.cos_neg]
      have e : Real.exp (-Real.exp s.re) * Real.exp (Real.exp s.re * Real.cos γ) =
          Real.exp (-((1 - Real.cos γ) * Real.exp s.re)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ C₁ * Real.exp (-Real.exp s.re) *
            (Real.exp s.re * Real.exp (Real.exp s.re * Real.cos γ)) := by gcongr
        _ = C₁ * (Real.exp s.re * (Real.exp (-Real.exp s.re) *
            Real.exp (Real.exp s.re * Real.cos γ))) := by ring
        _ ≤ C₁ * ((1 + Real.exp s.re) ^ 1 * Real.exp (-((1 - Real.cos γ) * Real.exp s.re))) := by
            rw [e, pow_one]; gcongr; linarith
        _ ≤ C₁ * K₂ := by gcongr
        _ ≤ _ := by linarith
    · have h1 := hglob s hs.ge (by rw [hs]; linarith)
      have h2 : Real.exp s.re ≤ 1 := Real.exp_le_one_iff.2 h
      refine h1.trans ?_
      have h3 : 0 ≤ C₁ * K₂ := by positivity
      have h4 : 1 + Real.exp s.re ≤ 2 := by linarith
      calc _ ≤ K₁ * M * 2 ^ (p + 2) * Real.exp (l * 2) * Real.exp 1 := by gcongr
        _ ≤ _ := by linarith
  -- the bound on the upper boundary
  obtain ⟨K₃, hK₃, hK₃'⟩ := pow_mul_exp_bound (p' + 2) hκ0
  have hupp : ∀ s : ℂ, s.im = ω → ‖χ s‖ ≤ K₁ * M' * K₃ := by
    intro s hs
    have hX := Real.exp_pos s.re
    have hre : (Complex.exp s).re ≤ 0 := by
      rw [Complex.exp_re, hs]
      exact mul_nonpos_of_nonneg_of_nonpos hX.le
        (Real.cos_nonpos_of_pi_div_two_le_of_le hω.le (by linarith))
    have h2 := hg' _ hre
    rw [hnz] at h2
    have h3 := hψ s (by rw [hs]; linarith) hs.le _ (by positivity) h2.1 h2.2
    have hc : Real.cos (s.im - γ) = -κ := by
      rw [hs, show ω - γ = γ + π / 2 by rw [hγ]; ring, Real.cos_add_pi_div_two]
    have h4 := hK₃' _ hX.le
    rw [hnχ, ← mul_assoc, hc, show Real.exp s.re * -κ = -(κ * Real.exp s.re) by ring]
    calc _ ≤ K₁ * (1 + Real.exp s.re) ^ 2 * (M' * (1 + Real.exp s.re) ^ p') *
          Real.exp (-(κ * Real.exp s.re)) := by gcongr
      _ = K₁ * M' * ((1 + Real.exp s.re) ^ (p' + 2) * Real.exp (-(κ * Real.exp s.re))) := by
          rw [pow_add]; ring
      _ ≤ _ := by gcongr
  -- regularity
  have hdχ : DiffContOnCl ℂ χ (Complex.im ⁻¹' Ioo 0 ω) := by
    have hA : Differentiable ℂ fun s : ℂ => alphaFn u (Complex.exp s) :=
      (isAlpha_alphaFn hu).entire.comp Complex.differentiable_exp
    have hBe : Differentiable ℂ fun s : ℂ => betaFn u (Complex.exp s) :=
      (isBeta_betaFn hu).entire.comp Complex.differentiable_exp
    have h1 : Differentiable ℂ fun s : ℂ =>
        s / (Real.log u : ℂ) * alphaFn u (Complex.exp s) + betaFn u (Complex.exp s) :=
      ((differentiable_id.div_const _).mul hA).add hBe
    have h2 : Differentiable ℂ fun s : ℂ => Complex.exp s * F s := by
      simp only [hF]; fun_prop
    exact (h1.diffContOnCl.sub (hd.smul hA.diffContOnCl)).smul h2.diffContOnCl
  -- the theorem of Phragmén and Lindelöf
  set C := max (C₁ * K₂ + K₁ * M * 2 ^ (p + 2) * Real.exp (l * 2) * Real.exp 1)
    (K₁ * M' * K₃) with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  have hPL : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → ‖χ s‖ ≤ C := by
    intro s h0 h1
    refine PhragmenLindelof.horizontal_strip hdχ ⟨1, ?_, ((p + 2 : ℕ) : ℝ) + l + 1, ?_⟩
      (fun z hz => (hlow z hz).trans (le_max_left _ _))
      (fun z hz => (hupp z hz).trans (le_max_right _ _)) h0 h1
    · rw [sub_zero, lt_div_iff₀ (by linarith)]; linarith
    · refine Asymptotics.IsBigO.of_bound (K₁ * M * Real.exp l) ?_
      rw [eventually_inf_principal]
      refine Eventually.of_forall fun z hz => ?_
      have hz : 0 < z.im ∧ z.im < ω := hz
      refine (hglob z hz.1.le hz.2.le).trans ?_
      have hX := Real.exp_pos z.re
      have hXE : Real.exp z.re ≤ Real.exp (1 * |z.re|) := by
        rw [one_mul]; exact Real.exp_le_exp.2 (le_abs_self _)
      have h5 : (1 + Real.exp z.re) ^ (p + 2) ≤ Real.exp (((p + 2 : ℕ) : ℝ) * Real.exp z.re) := by
        rw [Real.exp_nat_mul]
        gcongr
        rw [add_comm]; exact Real.add_one_le_exp _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ K₁ * M * Real.exp (((p + 2 : ℕ) : ℝ) * Real.exp z.re) *
            Real.exp (l * (1 + Real.exp z.re)) * Real.exp (Real.exp z.re) := by gcongr
        _ = K₁ * M * Real.exp l * Real.exp ((((p + 2 : ℕ) : ℝ) + l + 1) * Real.exp z.re) := by
            rw [mul_assoc, mul_assoc, mul_assoc (K₁ * M), ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add]
            congr 2; ring
        _ ≤ _ := by gcongr
  -- decay of `psi` on `Im s = π/2`
  refine ⟨C, κ, hC0, hκ0, fun s hs hre => ?_⟩
  have h1 := hPL s (by rw [hs]; linarith) (by rw [hs]; linarith)
  have hX : 1 ≤ Real.exp s.re := Real.one_le_exp hre
  rw [hnχ, hs, Real.cos_pi_div_two_sub, ← hκ] at h1
  have h2 : ‖psi u P s‖ * Real.exp (Real.exp s.re * κ) ≤ C := by
    refine le_trans ?_ h1
    gcongr
    exact le_mul_of_one_le_left (Real.exp_pos _).le hX
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm κ]
  exact h2

/-- For `u > 1` and `π/2 < ω < π` there is no function that is continuous on the strip `0 ≤ Im s ≤ ω`,
analytic in its interior, invariant there under `s ↦ s + ln u`, and equal to `Per(e^s)` for real `s`. -/
theorem no_extension {P : ℂ → ℂ} {ω : ℝ} (hω : π / 2 < ω) (hωπ : ω < π)
    (hd : DiffContOnCl ℂ P (Complex.im ⁻¹' Ioo 0 ω))
    (hper : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ ω → P (s + Real.log u) = P s)
    (hreal : ∀ x : ℝ, P x = perR u (Real.exp x)) : False := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  obtain ⟨C, κ, hC0, hκ0, hdec⟩ := psi_decay hu hω hωπ hd hper hreal
  obtain ⟨M', p', hM', hg'⟩ := growth_left hu
  have hnz : ∀ s : ℂ, ‖Complex.exp s‖ = Real.exp s.re := fun s => Complex.norm_exp s
  obtain ⟨K₄, hK₄, hK₄'⟩ := pow_mul_exp_bound (p' + 1) hκ0
  -- the contradiction
  have hkey : ∀ σ : ℝ, 0 ≤ σ → 1 + Real.exp σ ≤ 2 * C * M' * u ^ p' * K₄ := by
    intro σ hσ
    set s : ℂ := σ + (π / 2 : ℝ) * Complex.I with hs
    have hsre : s.re = σ := by simp [hs]
    have hsim : s.im = π / 2 := by simp [hs]
    have hs're : (s + Real.log u).re = σ + Real.log u := by simp [hs]
    have hs'im : (s + Real.log u).im = π / 2 := by simp [hs]
    have hW := psi_wronskian hu (hper s (by rw [hsim]; linarith) (by rw [hsim]; linarith))
    have h1 := hdec s hsim (by rw [hsre]; exact hσ)
    have h2 := hdec (s + Real.log u) hs'im (by rw [hs're]; linarith)
    have hre0 : ∀ t : ℂ, t.im = π / 2 → (Complex.exp t).re ≤ 0 := fun t ht => by
      rw [Complex.exp_re, ht, Real.cos_pi_div_two, mul_zero]
    have h3 := (hg' _ (hre0 s hsim)).1
    have h4 := (hg' _ (hre0 _ hs'im)).1
    rw [hnz, hsre] at h3
    rw [hnz, hs're, Real.exp_add, Real.exp_log hu0] at h4
    rw [hsre] at h1
    rw [hs're, Real.exp_add, Real.exp_log hu0] at h2
    set X := Real.exp σ with hX
    have hX0 : 0 < X := Real.exp_pos σ
    set E := Real.exp (-(κ * X)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have h2' : ‖psi u P (s + Real.log u)‖ ≤ C * E := by
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
      have : X ≤ X * u := le_mul_of_one_le_right hX0.le hu.le
      have := mul_le_mul_of_nonneg_left this hκ0.le
      linarith
    have hup1 : 1 ≤ u ^ p' := one_le_pow₀ hu.le
    have hG : M' * (1 + X * u) ^ p' ≤ M' * u ^ p' * (1 + X) ^ p' := by
      rw [mul_assoc, ← mul_pow]
      gcongr
      nlinarith
    have hG' : M' * (1 + X) ^ p' ≤ M' * u ^ p' * (1 + X) ^ p' := by
      have : 0 ≤ M' * (1 + X) ^ p' := by positivity
      nlinarith
    have h5 : 1 ≤ 2 * C * M' * u ^ p' * ((1 + X) ^ p' * E) := by
      calc (1 : ℝ) = ‖psi u P (s + Real.log u) * alphaFn u (Complex.exp s) -
          psi u P s * alphaFn u (Complex.exp (s + Real.log u))‖ := by rw [hW, norm_one]
        _ ≤ ‖psi u P (s + Real.log u)‖ * ‖alphaFn u (Complex.exp s)‖ +
            ‖psi u P s‖ * ‖alphaFn u (Complex.exp (s + Real.log u))‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ C * E * (M' * u ^ p' * (1 + X) ^ p') + C * E * (M' * u ^ p' * (1 + X) ^ p') := by
          have := h3.trans hG'
          have := h4.trans hG
          gcongr
        _ = _ := by ring
    have h6 := hK₄' X hX0.le
    have h7 : 0 ≤ 2 * C * M' * u ^ p' := by positivity
    calc 1 + X ≤ (1 + X) * (2 * C * M' * u ^ p' * ((1 + X) ^ p' * E)) :=
          le_mul_of_one_le_right (by positivity) h5
      _ = 2 * C * M' * u ^ p' * ((1 + X) ^ (p' + 1) * E) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  have h := hkey |2 * C * M' * u ^ p' * K₄| (abs_nonneg _)
  have h1 := Real.add_one_le_exp |2 * C * M' * u ^ p' * K₄|
  have h2 := le_abs_self (2 * C * M' * u ^ p' * K₄)
  linarith

end

end LumpSumPeriodicCorrectionNeverConstant
