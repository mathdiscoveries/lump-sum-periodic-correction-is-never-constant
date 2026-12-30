/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Entire
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Uniqueness of the entire solutions and the identity between them

A solution of the homogeneous equation that vanishes at `0` is zero, by comparison of leading
coefficients. Here `u > 1`, so the iterates `z/u^n` tend to `0`. The expression
`α(uz) α(z) + β(uz) α(z) - β(z) α(uz)` is invariant under `z ↦ z/u` and continuous at `0`.
It therefore equals its value `1` at `0` for every `z`. On `[0, ∞)` the function `α` is real,
at least `1` and nondecreasing.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology

theorem homogeneous_eq_zero {u : ℝ} (hu : 1 < u) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 0) (h : ∀ z : ℂ, f (u * z) + f (z / u) = 2 * Complex.exp z * f z) : f = 0 := by
  have hu0 : (u : ℂ) ≠ 0 := by
    have : u ≠ 0 := by linarith
    exact_mod_cast this
  have hA : AnalyticAt ℂ f 0 := hf.analyticAt 0
  by_contra hne
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro hev
    refine hne ?_
    exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
      (fun z _ => analyticAt_const) hev
  obtain ⟨n, g, hg, hg0, hfg⟩ := hA.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  simp only [sub_zero, smul_eq_mul] at hfg
  have hn : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    rw [h0, pow_zero, one_mul] at this
    exact hg0 this.symm
  have t1 : Tendsto (fun z : ℂ => (u : ℂ) * z) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℂ => (u : ℂ) * z := by fun_prop
    simpa using this.tendsto 0
  have t2 : Tendsto (fun z : ℂ => z / (u : ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℂ => z / (u : ℂ) := by fun_prop
    simpa using this.tendsto 0
  set φ : ℂ → ℂ := fun z => (u : ℂ) ^ n * g (u * z) + ((u : ℂ) ^ n)⁻¹ * g (z / u) -
    2 * Complex.exp z * g z with hφ
  have hφ0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z = 0 := by
    have h1 := (t1.eventually hfg).and ((t2.eventually hfg).and hfg)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ⟨e1, e2, e3⟩ hz
    have hz : z ≠ 0 := hz
    have e := h z
    rw [e1, e2, e3, mul_pow, div_pow] at e
    refine mul_left_cancel₀ (pow_ne_zero n hz) ?_
    rw [mul_zero, hφ]
    simp only
    rw [div_eq_mul_inv] at e
    linear_combination e
  have hcont : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := by
    have hg' : Tendsto g (𝓝 0) (𝓝 (g 0)) := hg.continuousAt
    have h1 := ((hg'.comp t1).const_mul ((u : ℂ) ^ n)).add ((hg'.comp t2).const_mul ((u : ℂ) ^ n)⁻¹)
    have h2 : Tendsto (fun z : ℂ => 2 * Complex.exp z * g z) (𝓝 0) (𝓝 (2 * Complex.exp 0 * g 0)) :=
      ((Complex.continuous_exp.tendsto 0).const_mul 2).mul hg'
    have h3 := (h1.sub h2).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [hφ, Function.comp_def] using h3
  have hval : φ 0 = 0 :=
    tendsto_nhds_unique (hcont.congr' hφ0) tendsto_const_nhds
  have hval2 : ((divisor u n : ℝ) : ℂ) * g 0 = 0 := by
    have : φ 0 = ((divisor u n : ℝ) : ℂ) * g 0 := by
      simp only [hφ, divisor, mul_zero, zero_div, Complex.exp_zero, inv_pow]
      push_cast
      ring
    rw [← this, hval]
  rcases mul_eq_zero.1 hval2 with h1 | h1
  · have := divisor_pos hu hn
    rw [Complex.ofReal_eq_zero] at h1
    linarith
  · exact hg0 h1

theorem isAlpha_unique {u : ℝ} (hu : 1 < u) {α α' : ℂ → ℂ} (h : IsAlpha u α) (h' : IsAlpha u α') :
    α = α' := by
  have := homogeneous_eq_zero hu (f := fun z => α z - α' z) (h.entire.sub h'.entire)
    (by simp [h.zero, h'.zero]) (fun z => by linear_combination h.eqn z - h'.eqn z)
  funext z
  exact sub_eq_zero.1 (congrFun this z)

theorem isBeta_unique {u : ℝ} (hu : 1 < u) {α β β' : ℂ → ℂ} (h : IsBeta u α β)
    (h' : IsBeta u α β') : β = β' := by
  have := homogeneous_eq_zero hu (f := fun z => β z - β' z) (h.entire.sub h'.entire)
    (by simp [h.zero, h'.zero]) (fun z => by linear_combination h.eqn z - h'.eqn z)
  funext z
  exact sub_eq_zero.1 (congrFun this z)

/-- For `u > 1` there is exactly one `α` with `IsAlpha u α`, and for it there is exactly one `β` with
`IsBeta u α β`. -/
theorem exists_unique_entire_solutions (u : ℝ) (hu : 1 < u) :
    (∃! α : ℂ → ℂ, IsAlpha u α) ∧ ∀ α : ℂ → ℂ, IsAlpha u α → ∃! β : ℂ → ℂ, IsBeta u α β := by
  refine ⟨⟨alphaFn u, isAlpha_alphaFn hu, fun α h => isAlpha_unique hu h (isAlpha_alphaFn hu)⟩,
    fun α h => ?_⟩
  rw [isAlpha_unique hu h (isAlpha_alphaFn hu)]
  exact ⟨betaFn u, isBeta_betaFn hu, fun β h => isBeta_unique hu h (isBeta_betaFn hu)⟩

/-- For `u > 1` and the functions `α`, `β`, the identity
`α(uz) α(z) + β(uz) α(z) - β(z) α(uz) = 1` holds for all complex `z`. -/
theorem wronskian_eq_one (u : ℝ) (hu : 1 < u) (α β : ℂ → ℂ) (hα : IsAlpha u α)
    (hβ : IsBeta u α β) (z : ℂ) :
    α (u * z) * α z + β (u * z) * α z - β z * α (u * z) = 1 := by
  have hu0 : (u : ℂ) ≠ 0 := by
    have : u ≠ 0 := by linarith
    exact_mod_cast this
  set W : ℂ → ℂ := fun z => α (u * z) * α z + β (u * z) * α z - β z * α (u * z) with hW
  have hstep : ∀ z, W z = W (z * (u : ℂ)⁻¹) := by
    intro z
    have e : (u : ℂ) * (z * (u : ℂ)⁻¹) = z := by field_simp
    have h1 := hα.eqn z
    have h2 := hβ.eqn z
    rw [div_eq_mul_inv] at h1 h2
    simp only [hW, e]
    linear_combination α z * h2 - β z * h1
  have hiter : ∀ n : ℕ, W z = W (z * (u : ℂ)⁻¹ ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hstep, pow_succ, mul_assoc]
  have hlim : Tendsto (fun n : ℕ => z * (u : ℂ)⁻¹ ^ n) atTop (𝓝 0) := by
    have h1 : ‖(u : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact inv_lt_one_of_one_lt₀ hu
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).const_mul z
  have hc : Continuous W := by
    have := hα.entire.continuous
    have := hβ.entire.continuous
    fun_prop
  have h1 : Tendsto (fun n : ℕ => W (z * (u : ℂ)⁻¹ ^ n)) atTop (𝓝 (W 0)) :=
    (hc.tendsto 0).comp hlim
  have h2 : W 0 = 1 := by simp [hW, hα.zero, hβ.zero]
  have h3 : Tendsto (fun _ : ℕ => W z) atTop (𝓝 (W 0)) := h1.congr fun n => (hiter n).symm
  rw [← h2]
  exact tendsto_nhds_unique tendsto_const_nhds h3

/-! ### Real values -/

/-- The sum of a power series at a real point. -/
noncomputable def realSum (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, a n * x ^ n

theorem powerSum_ofReal (a : ℕ → ℝ) (x : ℝ) : powerSum a (x : ℂ) = (realSum a x : ℂ) := by
  unfold powerSum realSum
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; rfl

/-- The restriction of `α` to the real line. -/
noncomputable def aR (u : ℝ) (x : ℝ) : ℝ := realSum (alphaCoeff u) x

/-- The restriction of `β` to the real line. -/
noncomputable def bR (u : ℝ) (x : ℝ) : ℝ := realSum (betaCoeff u) x

theorem alphaFn_ofReal (u x : ℝ) : alphaFn u (x : ℂ) = (aR u x : ℂ) := powerSum_ofReal _ x

theorem betaFn_ofReal (u x : ℝ) : betaFn u (x : ℂ) = (bR u x : ℂ) := powerSum_ofReal _ x

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem alphaCoeff_nonneg (n : ℕ) : 0 ≤ alphaCoeff u n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [alphaCoeff, recSeq]
    · unfold alphaCoeff
      rw [recSeq, sub_zero]
      refine div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => ?_))
        (divisor_pos hu (Nat.succ_ne_zero n)).le
      exact div_nonneg (ih k k.2) (Nat.cast_nonneg _)

/-- The Taylor coefficients of `α` are positive. -/
theorem alphaCoeff_pos (n : ℕ) : 0 < alphaCoeff u n := by
  rcases n with _ | n
  · simp [alphaCoeff, recSeq]
  · have h0 : ∀ k, 0 ≤ alphaCoeff u k := alphaCoeff_nonneg hu
    have e : alphaCoeff u (n + 1) = (2 * ∑ k : Fin (n + 1), alphaCoeff u k /
        ((n + 1 - k : ℕ).factorial : ℝ)) / divisor u (n + 1) := by
      unfold alphaCoeff; rw [recSeq, sub_zero]
    rw [e]
    refine div_pos (mul_pos two_pos (Finset.sum_pos' (fun k _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩))
      (divisor_pos hu (Nat.succ_ne_zero n))
    · exact div_nonneg (h0 k) (Nat.cast_nonneg _)
    · have : alphaCoeff u ((0 : Fin (n + 1)) : ℕ) = 1 := by simp [alphaCoeff, recSeq]
      rw [this]; positivity

theorem summable_aR {x : ℝ} (hx : 0 ≤ x) : Summable fun n => alphaCoeff u n * x ^ n := by
  have := summable_powerSum (alphaCoeff_bound hu) hx
  simpa only [abs_of_nonneg (alphaCoeff_nonneg hu _)] using this

theorem aR_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : aR u x ≤ aR u y := by
  refine (summable_aR hu hx).tsum_le_tsum (fun n => ?_) (summable_aR hu (hx.trans hxy))
  have := alphaCoeff_nonneg hu n
  gcongr

theorem aR_zero : aR u 0 = 1 := by
  have h := (isAlpha_alphaFn hu).zero
  rw [← Complex.ofReal_zero, alphaFn_ofReal] at h
  exact_mod_cast h

theorem bR_zero : bR u 0 = 0 := by
  have h := (isBeta_betaFn hu).zero
  rw [← Complex.ofReal_zero, betaFn_ofReal] at h
  exact_mod_cast h

theorem one_le_aR {x : ℝ} (hx : 0 ≤ x) : 1 ≤ aR u x := by
  rw [← aR_zero hu]; exact aR_mono hu le_rfl hx

theorem aR_pos {x : ℝ} (hx : 0 ≤ x) : 0 < aR u x := lt_of_lt_of_le one_pos (one_le_aR hu hx)

theorem continuous_aR : Continuous (aR u) := by
  have h : aR u = fun x : ℝ => (alphaFn u (x : ℂ)).re := by
    funext x; rw [alphaFn_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    ((isAlpha_alphaFn hu).entire.continuous.comp Complex.continuous_ofReal)

theorem continuous_bR : Continuous (bR u) := by
  have h : bR u = fun x : ℝ => (betaFn u (x : ℂ)).re := by
    funext x; rw [betaFn_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    ((isBeta_betaFn hu).entire.continuous.comp Complex.continuous_ofReal)

theorem aR_eqn (x : ℝ) : aR u (u * x) + aR u (x / u) = 2 * Real.exp x * aR u x := by
  have h := (isAlpha_alphaFn hu).eqn x
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, alphaFn_ofReal, alphaFn_ofReal, alphaFn_ofReal,
    ← Complex.ofReal_exp] at h
  exact_mod_cast h

theorem bR_eqn (x : ℝ) : bR u (u * x) + bR u (x / u) =
    2 * Real.exp x * bR u x - aR u (u * x) + aR u (x / u) := by
  have h := (isBeta_betaFn hu).eqn x
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, alphaFn_ofReal, alphaFn_ofReal, betaFn_ofReal,
    betaFn_ofReal, betaFn_ofReal, ← Complex.ofReal_exp] at h
  exact_mod_cast h

theorem wronskian_real (x : ℝ) :
    aR u (u * x) * aR u x + bR u (u * x) * aR u x - bR u x * aR u (u * x) = 1 := by
  have h := wronskian_eq_one u hu _ _ (isAlpha_alphaFn hu) (isBeta_betaFn hu) x
  rw [← Complex.ofReal_mul, alphaFn_ofReal, alphaFn_ofReal, betaFn_ofReal, betaFn_ofReal] at h
  exact_mod_cast h

/-- `α(ux) ≥ e^x` for `x ≥ 0`. -/
theorem exp_le_aR {x : ℝ} (hx : 0 ≤ x) : Real.exp x ≤ aR u (u * x) := by
  have hu0 : 0 < u := by linarith
  have h1 := aR_eqn hu x
  have h2 : aR u (x / u) ≤ aR u x := aR_mono hu (by positivity) (div_le_self hx hu.le)
  have h3 := one_le_aR hu hx
  have h4 := Real.one_le_exp hx
  nlinarith

end

end LumpSumPeriodicCorrectionNeverConstant
