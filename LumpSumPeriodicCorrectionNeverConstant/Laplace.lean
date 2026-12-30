/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Compare
public import LumpSumPeriodicCorrectionNeverConstant.LimitVariable
public import LumpSumPeriodicCorrectionNeverConstant.Solutions

/-!
# The Laplace transform of `Z`

For `u > 1` and `x ≥ 0`, both the Laplace transform at `x` of the sum along the chain started at `i`
and an explicit combination of `α` and `β`, divided by `i + 1`, solve the same one-step equation and
tend to `1` as `i → ∞`. So they agree. The Laplace transform also gives the stationary solution used
in `Compare.lean`.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology

/-- The Laplace transform at `x` of the sum along the chain started at `i`. -/
noncomputable def lapFrom (u x : ℝ) (i : ℕ) : ℝ :=
  ∫ ω, Real.exp (-(x * pathSumFrom u i ω)) ∂driveLaw

/-- The numerator of the explicit solution. -/
noncomputable def expl (u x : ℝ) (k : ℕ) : ℝ :=
  (k + bR u (u * x) / aR u (u * x)) * aR u (u * x * u⁻¹ ^ k) - bR u (u * x * u⁻¹ ^ k)

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem pathSumFrom_nonneg (i : ℕ) (ω : ℕ → unitInterval) : 0 ≤ pathSumFrom u i ω :=
  tsum_nonneg fun _ => term_nonneg hu _

theorem measurable_expSum (x : ℝ) (i : ℕ) :
    Measurable fun ω => Real.exp (-(x * pathSumFrom u i ω)) :=
  ((measurable_pathSumFrom hu i).const_mul x).neg.exp

theorem expSum_bound {x : ℝ} (hx : 0 ≤ x) (i : ℕ) (ω : ℕ → unitInterval) :
    ‖Real.exp (-(x * pathSumFrom u i ω))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := mul_nonneg hx (pathSumFrom_nonneg hu i ω)
  linarith

theorem integrable_expSum {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    Integrable (fun ω => Real.exp (-(x * pathSumFrom u i ω))) driveLaw :=
  Integrable.of_bound (measurable_expSum hu x i).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => expSum_bound hu hx i ω)

theorem pathSumFrom_step (i : ℕ) : ∀ᵐ ω ∂driveLaw, pathSumFrom u i ω =
    u⁻¹ ^ i + pathSumFrom u (move i (ω 0)) (shift ω) := by
  filter_upwards [ae_summable hu i] with ω hω
  unfold pathSumFrom
  rw [hω.tsum_eq_zero_add, ← term_eq_pow]
  simp only [chainFrom_succ]
  rfl

theorem lapFrom_step {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : lapFrom u x i * Real.exp (x * u⁻¹ ^ i) =
    upP i * lapFrom u x (i + 1) + downP i * lapFrom u x (i - 1) := by
  unfold lapFrom
  rw [← integral_step i (fun j ω => Real.exp (-(x * pathSumFrom u j ω)))
    (measurable_expSum hu x) (expSum_bound hu hx), ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [pathSumFrom_step hu i] with ω hω
  rw [hω, ← Real.exp_add]
  congr 1; ring

theorem lapFrom_nonneg (x : ℝ) (i : ℕ) : 0 ≤ lapFrom u x i :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem lapFrom_le_one {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : lapFrom u x i ≤ 1 := by
  have := integral_mono (integrable_expSum hu hx i) (integrable_const (1 : ℝ)) fun ω => by
    have := expSum_bound hu hx i ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this
  simpa [lapFrom] using this

theorem one_sub_lapFrom_le {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    1 - lapFrom u x i ≤ x * (2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3) / (i + 1) := by
  have h1 : 1 - lapFrom u x i ≤ x * (green u (i + 1) / (i + 1)) := by
    rw [← integral_pathSumFrom hu i, ← integral_const_mul]
    have e : 1 - lapFrom u x i = ∫ ω, (1 - Real.exp (-(x * pathSumFrom u i ω))) ∂driveLaw := by
      rw [integral_sub (integrable_const _) (integrable_expSum hu hx i)]; simp [lapFrom]
    rw [e]
    refine integral_mono ((integrable_const _).sub (integrable_expSum hu hx i))
      ((integrable_pathSumFrom hu i).const_mul x) fun ω => ?_
    have := Real.add_one_le_exp (-(x * pathSumFrom u i ω))
    simp only [Pi.sub_apply]
    linarith
  refine h1.trans ?_
  rw [mul_div_assoc]
  have := green_le hu (i + 1)
  gcongr

theorem tendsto_lapFrom {x : ℝ} (hx : 0 ≤ x) : Tendsto (lapFrom u x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun i : ℕ => 1 - x * (2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3) / ((i : ℝ) + 1)) atTop
      (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun i => ?_)
    (lapFrom_le_one hu hx)
  have := one_sub_lapFrom_le hu hx i
  simp only
  linarith

theorem expl_zero {x : ℝ} (hx : 0 ≤ x) : expl u x 0 = 0 := by
  have := (aR_pos hu (show 0 ≤ u * x by positivity)).ne'
  simp only [expl, pow_zero, mul_one, Nat.cast_zero, zero_add]
  field_simp
  ring

theorem expl_step (x : ℝ) (k : ℕ) : expl u x (k + 2) + expl u x k =
    2 * Real.exp (x * u⁻¹ ^ k) * expl u x (k + 1) := by
  have hu0 : u ≠ 0 := by linarith
  have e1 : u * (x * u⁻¹ ^ k) = u * x * u⁻¹ ^ k := by ring
  have e2 : x * u⁻¹ ^ k / u = u * x * u⁻¹ ^ (k + 2) := by
    rw [pow_add]; field_simp
  have e3 : u * x * u⁻¹ ^ (k + 1) = x * u⁻¹ ^ k := by rw [pow_succ]; field_simp
  have h1 := aR_eqn hu (x * u⁻¹ ^ k)
  have h2 := bR_eqn hu (x * u⁻¹ ^ k)
  rw [e1, e2] at h1 h2
  simp only [expl, e3]
  push_cast
  linear_combination (k + 1 + bR u (u * x) / aR u (u * x)) * h1 - h2

theorem expl_one {x : ℝ} (hx : 0 ≤ x) : expl u x 1 = 1 / aR u (u * x) := by
  have hu0 : u ≠ 0 := by linarith
  have h := (aR_pos hu (show 0 ≤ u * x by positivity)).ne'
  have h1 := wronskian_real hu x
  have e : u * x * u⁻¹ = x := by field_simp
  simp only [expl, pow_one, e, Nat.cast_one]
  field_simp
  linear_combination h1

theorem tendsto_expl (x : ℝ) : Tendsto (fun i : ℕ => expl u x (i + 1) / ((i : ℝ) + 1)) atTop
    (𝓝 1) := by
  have hr := inv_mem hu
  have h0 : Tendsto (fun i : ℕ => u * x * u⁻¹ ^ (i + 1)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp
      (tendsto_add_atTop_nat 1)).const_mul (u * x)
    simpa using this
  have ha : Tendsto (fun i : ℕ => aR u (u * x * u⁻¹ ^ (i + 1))) atTop (𝓝 1) := by
    have := ((continuous_aR hu).tendsto 0).comp h0
    rwa [aR_zero hu] at this
  have hb : Tendsto (fun i : ℕ => bR u (u * x * u⁻¹ ^ (i + 1))) atTop (𝓝 0) := by
    have := ((continuous_bR hu).tendsto 0).comp h0
    rwa [bR_zero hu] at this
  have hn : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (hn.const_mul (bR u (u * x) / aR u (u * x)))).mul ha |>.sub (hb.mul hn)
  simp only [mul_zero, add_zero, mul_one, sub_zero] at h
  refine h.congr fun i => ?_
  unfold expl
  push_cast
  field_simp

/-- The Laplace transform from the start `i` is `expl u x (i + 1) / (i + 1)`. -/
theorem lapFrom_eq {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    lapFrom u x i = expl u x (i + 1) / ((i : ℝ) + 1) := by
  set M : ℕ → ℝ := fun i => expl u x (i + 1) / ((i : ℝ) + 1) with hM
  have hM1 : ∀ i, M i * Real.exp (x * u⁻¹ ^ i) = upP i * M (i + 1) + downP i * M (i - 1) := by
    intro i
    have h := expl_step hu x i
    have h2 : downP i * M (i - 1) = expl u x i / (2 * i + 2) := by
      rcases i with _ | i
      · simp [downP, expl_zero hu hx]
      · simp only [hM, downP, Nat.add_sub_cancel]; push_cast; field_simp
    rw [h2]
    simp only [hM, upP]
    generalize Real.exp (x * u⁻¹ ^ i) = e at h ⊢
    push_cast
    field_simp
    linear_combination -((i : ℝ) + 2) * h
  have hprop := step_solution_unique (lapFrom_step hu hx) hM1
  have hM0 : M 0 = 1 / aR u (u * x) := by simp [hM, expl_one hu hx]
  have hM0' : M 0 ≠ 0 := by
    have := aR_pos hu (show 0 ≤ u * x by have : 0 < u := by linarith
                                         positivity)
    rw [hM0]; positivity
  have h1 : Tendsto (fun i => lapFrom u x i * M 0) atTop (𝓝 (1 * M 0)) :=
    (tendsto_lapFrom hu hx).mul_const _
  have h2 : Tendsto (fun i => M i * lapFrom u x 0) atTop (𝓝 (1 * lapFrom u x 0)) :=
    (tendsto_expl hu x).mul_const _
  have h3 : M 0 = lapFrom u x 0 := by
    have := tendsto_nhds_unique (h1.congr hprop) h2
    simpa using this
  have h4 := hprop i
  rw [← h3] at h4
  exact mul_right_cancel₀ hM0' h4

theorem lapFrom_zero {x : ℝ} (hx : 0 ≤ x) : lapFrom u x 0 = 1 / aR u (u * x) := by
  rw [lapFrom_eq hu hx]; simp [expl_one hu hx]

/-- The Laplace transform of `Z`. -/
theorem integral_exp_limitVar {x : ℝ} (hx : 0 ≤ x) :
    ∫ p, Real.exp (-(x * limitVar u p)) ∂pairLaw = 1 / (aR u x * aR u (u * x)) := by
  have hu0 : 0 < u := by linarith
  have e : ∀ p : (ℕ → unitInterval) × (ℕ → unitInterval), Real.exp (-(x * limitVar u p)) =
      Real.exp (-(x * pathSumFrom u 0 p.1)) * Real.exp (-(x / u * pathSumFrom u 0 p.2)) := by
    intro p
    rw [← Real.exp_add, limitVar, pathSum_eq, pathSum_eq]
    congr 1; field_simp; ring
  simp only [e]
  unfold pairLaw
  rw [integral_prod_mul (fun ω => Real.exp (-(x * pathSumFrom u 0 ω)))
    (fun ω => Real.exp (-(x / u * pathSumFrom u 0 ω)))]
  have h1 := lapFrom_zero hu hx
  have h2 := lapFrom_zero hu (show 0 ≤ x / u by positivity)
  rw [show u * (x / u) = x by field_simp] at h2
  unfold lapFrom at h1 h2
  rw [h1, h2, one_div_mul_one_div, mul_comm]

/-! ### The stationary solution -/

omit hu in
/-- The weight `x r^{k-1}` of the state `k ≥ 1`, with `r = 1/u`. -/
noncomputable def lapWeight (u x : ℝ) (k : ℕ) : ℝ := x * u⁻¹ ^ (k - 1)

omit hu in
/-- The stationary solution, equal to `k E_{k-1} e^{-xA}` for `k ≥ 1`. -/
noncomputable def lapSol (u x : ℝ) (k : ℕ) : ℝ := k * lapFrom u x (k - 1)

theorem lapSol_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : lapSol u x k = expl u x k := by
  rcases k with _ | k
  · simp [lapSol, expl_zero hu hx]
  · unfold lapSol
    rw [Nat.add_sub_cancel, lapFrom_eq hu hx]
    push_cast; field_simp

theorem summable_sq_mul_pow : Summable fun i : ℕ => (i : ℝ) * (u⁻¹ ^ (i - 1) * i) := by
  have hr := inv_mem hu
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖u⁻¹‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2)).mul_left u
  have hu0 : u ≠ 0 := by linarith
  refine h.congr fun i => ?_
  rcases i with _ | i
  · simp
  · rw [Nat.add_sub_cancel, pow_succ u⁻¹]; field_simp

theorem stationary {x : ℝ} (hx : 0 ≤ x) :
    Stationary (lapWeight u x) (lapSol u x) (x * (2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3)) := by
  have hr := inv_mem hu
  have hw : ∀ k, 0 ≤ lapWeight u x k := fun k => by unfold lapWeight; have := hr.1; positivity
  have hwx : ∀ k, lapWeight u x k ≤ x := fun k => by
    unfold lapWeight
    exact mul_le_of_le_one_right hx (pow_le_one₀ hr.1.le hr.2.le)
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_⟩
  · have hs := (summable_sq_mul_pow hu).mul_left (x * Real.exp x)
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
    · have := Real.one_le_exp (hw i)
      exact mul_nonneg (Nat.cast_nonneg i) (mul_nonneg (by linarith) (Nat.cast_nonneg i))
    · have h1 : Real.exp (lapWeight u x i) - 1 ≤ lapWeight u x i * Real.exp x := by
        have h2 := Real.add_one_le_exp (-lapWeight u x i)
        have h3 : Real.exp (lapWeight u x i) * Real.exp (-lapWeight u x i) = 1 := by
          rw [← Real.exp_add]; simp
        have h4 := Real.exp_pos (lapWeight u x i)
        have h5 : Real.exp (lapWeight u x i) ≤ Real.exp x := Real.exp_le_exp.2 (hwx i)
        have h6 := hw i
        nlinarith
      calc (i : ℝ) * ((Real.exp (lapWeight u x i) - 1) * i)
          ≤ i * (lapWeight u x i * Real.exp x * i) := by gcongr
        _ = _ := by unfold lapWeight; ring
  · intro k
    rcases k with _ | k
    · simp [lapSol, dampStep, killStep]
    · have h := lapFrom_step hu hx k
      have h2 : downP k * lapFrom u x (k - 1) = lapSol u x k / (2 * k + 2) := by
        unfold downP lapSol; ring
      rw [h2] at h
      have h3 : lapSol u x (k + 2) = (k + 2) * lapFrom u x (k + 1) := by
        unfold lapSol; push_cast; rfl
      have h4 : lapSol u x (k + 1) = (k + 1) * lapFrom u x k := by
        unfold lapSol; push_cast; rfl
      have h5 : Real.exp (-lapWeight u x (k + 1)) * Real.exp (x * u⁻¹ ^ k) = 1 := by
        rw [← Real.exp_add]; simp [lapWeight]
      rw [dampStep, killStep_succ, h3, h4]
      unfold upP at h
      have h6 : lapFrom u x k * Real.exp (x * u⁻¹ ^ k) * (k + 1) =
          ((k + 2) * lapFrom u x (k + 1) + lapSol u x k) / 2 := by
        rw [h]; field_simp
      rw [← h6]
      linear_combination -((k : ℝ) + 1) * lapFrom u x k * h5
  · exact fun k => mul_nonneg (Nat.cast_nonneg k) (lapFrom_nonneg hu x _)
  · exact fun k => mul_le_of_le_one_right (Nat.cast_nonneg k) (lapFrom_le_one hu hx _)
  · intro k
    have hA : 0 ≤ x * (2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3) := by
      have := hr.1; have : 0 < 1 - u⁻¹ := by linarith [hr.2]
      positivity
    rcases k with _ | k
    · simpa [lapSol] using hA
    · have h := one_sub_lapFrom_le hu hx k
      rw [le_div_iff₀ (by positivity)] at h
      unfold lapSol
      rw [Nat.add_sub_cancel]
      push_cast
      linarith

/-- The difference of two stationary solutions at neighbouring levels is `α(x r^d)` times the Laplace
transform of `Z`. -/
theorem lapSol_sub {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    lapSol u x (d + 1) - lapSol u (x / u) d =
      aR u (x * u⁻¹ ^ d) * (1 / (aR u x * aR u (u * x))) := by
  have hu0 : 0 < u := by linarith
  rw [lapSol_eq hu hx, lapSol_eq hu (show 0 ≤ x / u by positivity)]
  have h1 := (aR_pos hu hx).ne'
  have h2 := (aR_pos hu (show 0 ≤ u * x by positivity)).ne'
  have e1 : u * x * u⁻¹ ^ (d + 1) = x * u⁻¹ ^ d := by rw [pow_succ]; field_simp
  have e2 : u * (x / u) = x := by field_simp
  have h3 := wronskian_real hu x
  simp only [expl, e1, e2]
  generalize aR u (x * u⁻¹ ^ d) = a
  generalize bR u (x * u⁻¹ ^ d) = b
  push_cast
  field_simp
  linear_combination a * h3

end

/-- For `u > 1` and `x ≥ 0`, `E e^{-xZ} = 1 / (α(x) α(ux))`, where neither factor is zero. -/
theorem laplace_limitVar (u : ℝ) (hu : 1 < u) (α : ℂ → ℂ) (hα : IsAlpha u α) (x : ℝ)
    (hx : 0 ≤ x) :
    α x ≠ 0 ∧ α (u * x) ≠ 0 ∧
      ((∫ p, Real.exp (-(x * limitVar u p)) ∂pairLaw : ℝ) : ℂ) = 1 / (α x * α (u * x)) := by
  have hu0 : 0 < u := by linarith
  rw [isAlpha_unique hu hα (isAlpha_alphaFn hu), ← Complex.ofReal_mul, alphaFn_ofReal,
    alphaFn_ofReal, integral_exp_limitVar hu hx]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (aR_pos hu hx).ne'
  · exact_mod_cast (aR_pos hu (show 0 ≤ u * x by positivity)).ne'
  · push_cast; rfl

end LumpSumPeriodicCorrectionNeverConstant
