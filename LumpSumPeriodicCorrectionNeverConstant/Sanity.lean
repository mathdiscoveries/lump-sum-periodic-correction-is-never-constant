/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Main
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests of the statement

Part 1 gives hypothesis-satisfiability witnesses: for each theorem of `Challenge.lean`, values of all
its variables for which every hypothesis holds. Part 2 tests every definition of `Challenge.lean`,
with at least one fact that holds and one that fails.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant.Sanity

open LumpSumPeriodicCorrectionNeverConstant
open MeasureTheory Filter Topology
open scoped Real

/-! ## 1. Hypothesis-satisfiability witnesses -/

theorem dca_correction_never_constant_never_analytic_hypotheses :
    ∃ u : ℝ, ∃ _ : 1 < u, True := ⟨2, by norm_num, trivial⟩

theorem correction_regular_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True := ⟨2, by norm_num, trivial⟩

theorem harmonic_limsup_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True := ⟨2, by norm_num, trivial⟩

theorem harmonics_nonzero_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True := ⟨2, by norm_num, trivial⟩

theorem correction_not_analytic_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True :=
  ⟨2, by norm_num, trivial⟩

theorem limit_points_eq_interval_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True :=
  ⟨2, by norm_num, trivial⟩

theorem no_analytic_periodic_function_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True :=
  ⟨2, by norm_num, trivial⟩

theorem limitVar_facts_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True := ⟨2, by norm_num, trivial⟩

theorem win_probability_expansion_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True :=
  ⟨2, by norm_num, trivial⟩

theorem win_probability_asymptotic_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True :=
  ⟨2, by norm_num, trivial⟩

theorem exists_unique_entire_solutions_hypotheses : ∃ u : ℝ, ∃ _ : 1 < u, True :=
  ⟨2, by norm_num, trivial⟩

theorem wronskian_eq_one_hypotheses :
    ∃ u : ℝ, ∃ _ : 1 < u, ∃ α β : ℂ → ℂ, ∃ _ : IsAlpha u α, ∃ _ : IsBeta u α β, ∃ _ : ℂ, True :=
  ⟨2, by norm_num, alphaFn 2, betaFn 2, isAlpha_alphaFn (by norm_num), isBeta_betaFn (by norm_num),
    1, trivial⟩

theorem laplace_limitVar_hypotheses :
    ∃ u : ℝ, ∃ _ : 1 < u, ∃ α : ℂ → ℂ, ∃ _ : IsAlpha u α, ∃ x : ℝ, ∃ _ : 0 ≤ x, True :=
  ⟨2, by norm_num, alphaFn 2, isAlpha_alphaFn (by norm_num), 1, by norm_num, trivial⟩

theorem per_mul_self_hypotheses :
    ∃ u : ℝ, ∃ _ : 1 < u, ∃ α β : ℂ → ℂ, ∃ _ : IsAlpha u α, ∃ _ : IsBeta u α β,
      ∃ x : ℝ, ∃ _ : 0 < x, True :=
  ⟨2, by norm_num, alphaFn 2, betaFn 2, isAlpha_alphaFn (by norm_num), isBeta_betaFn (by norm_num),
    1, by norm_num, trivial⟩

theorem per_harmonics_hypotheses :
    ∃ u : ℝ, ∃ _ : 1 < u, ∃ α β : ℂ → ℂ, ∃ _ : IsAlpha u α, ∃ _ : IsBeta u α β,
      ∃ m : ℤ, ∃ _ : m ≠ 0, True :=
  ⟨2, by norm_num, alphaFn 2, betaFn 2, isAlpha_alphaFn (by norm_num), isBeta_betaFn (by norm_num),
    1, by norm_num, trivial⟩

theorem survProb_eq_centralWeight_hypotheses : ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨3, by norm_num, trivial⟩

theorem chain_path_law_hypotheses : ∃ _ : ℕ, ∃ y : ℕ → ℕ, ∃ _ : y 0 = 0, True :=
  ⟨3, fun t => t, rfl, trivial⟩

/-! ## 2. Tests of the definitions -/

/-! ### The walk and the two probabilities -/

/-- One up-step followed by two down-steps ends at `-1`. -/
theorem walk_test : walk ![true, false, false] 3 = -1 := by decide

theorem walk_fails : walk ![true, false, false] 1 ≠ 0 := by decide

/-- With two dates and `u = 2` the single investment wins exactly when the price goes up. -/
theorem winProbAt_test : winProbAt 2 2 2 = 1 / 2 := by
  have h : {ω : Fin (2 - 1) → Bool | ∑ t ∈ Finset.range 2, (2 : ℝ) ^ (-(walk ω t)) < 2} =
      {fun _ => true} := by
    ext ω
    have e : ω = fun _ => ω 0 := by
      funext i
      have hi : i = 0 := Fin.ext (by have := i.2; have h0 : ((0 : Fin (2 - 1)) : ℕ) = 0 := rfl; omega)
      rw [hi]
    have h0 : walk ω 0 = 0 := by simp [walk]
    have h1 : walk ω 1 = if ω 0 then 1 else -1 := by simp [walk]
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.sum_range_succ, Finset.sum_range_one, h0,
      h1]
    rcases hω : ω 0 with _ | _
    · rw [hω] at e
      constructor
      · intro h; norm_num at h
      · intro h; rw [h] at hω; exact absurd hω (by decide)
    · rw [hω] at e
      constructor
      · intro _; exact e
      · intro _; norm_num
  have hc : Nat.card {ω : Fin (2 - 1) → Bool //
      ∑ t ∈ Finset.range 2, (2 : ℝ) ^ (-(walk ω t)) < 2} = 1 := by
    rw [← Set.coe_ofPred, Nat.card_coe_set_eq, h, Set.ncard_singleton]
  unfold winProbAt
  rw [hc]
  norm_num

/-- With one date the two plans agree, and a tie is not a win. -/
theorem winProbAt_tie (u : ℝ) : winProbAt u 1 1 = 0 := by
  have : IsEmpty {ω : Fin (1 - 1) → Bool // ∑ t ∈ Finset.range 1, u ^ (-(walk ω t)) < 1} :=
    ⟨fun ω => by have := ω.2; simp [walk] at this⟩
  unfold winProbAt
  rw [Nat.card_of_isEmpty]
  simp

theorem winProbAt_fails : winProbAt 2 2 2 ≠ 1 := by rw [winProbAt_test]; norm_num

/-- Of the four sign sequences of length two, two keep the walk nonnegative. -/
theorem survProb_test : survProb 3 = 1 / 2 := by
  have hc : Nat.card {ω : Fin (3 - 1) → Bool // ∀ t ∈ Finset.range 3, 0 ≤ walk ω t} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  unfold survProb
  rw [hc]
  norm_num

theorem survProb_fails : survProb 3 ≠ 1 := by rw [survProb_test]; norm_num

theorem centralWeight_test : centralWeight 4 = 3 / 8 := by
  norm_num [centralWeight]

theorem centralWeight_fails : centralWeight 4 ≠ 1 / 2 := by rw [centralWeight_test]; norm_num

/-! ### The chain and its law -/

theorem stepProb_test : stepProb 0 1 = 1 ∧ stepProb 1 2 = 3 / 4 ∧ stepProb 1 0 = 1 / 4 := by
  norm_num [stepProb]

theorem stepProb_fails : stepProb 1 1 ≠ 1 := by norm_num [stepProb]

/-- Two driving points are independent and uniform. -/
theorem driveLaw_test :
    driveLaw {ω | (ω 0 : ℝ) ≤ 1 / 2 ∧ (ω 1 : ℝ) ≤ 3 / 4} = ENNReal.ofReal (3 / 8) := by
  have h : {ω : ℕ → unitInterval | (ω 0 : ℝ) ≤ 1 / 2 ∧ (ω 1 : ℝ) ≤ 3 / 4} =
      Set.pi (({0, 1} : Finset ℕ) : Set ℕ)
        (fun i => {x : unitInterval | (x : ℝ) ≤ if i = 0 then 1 / 2 else 3 / 4}) := by
    ext ω; simp
  rw [h, driveLaw, Measure.infinitePi_pi _ (fun i _ => measurableSet_le_coe _),
    Finset.prod_pair (by norm_num), volume_le _ (by norm_num) (by norm_num),
    volume_le _ (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem driveLaw_fails :
    driveLaw {ω | (ω 0 : ℝ) ≤ 1 / 2 ∧ (ω 1 : ℝ) ≤ 3 / 4} ≠ 1 := by
  rw [driveLaw_test, Ne, ENNReal.ofReal_eq_one]; norm_num

/-- If every driving point is `0`, the chain always moves up. -/
theorem chain_up (t : ℕ) : chain (fun _ => 0) t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : ((0 : unitInterval) : ℝ) ≤ ((t : ℝ) + 2) / (2 * t + 2) := by
      rw [Set.Icc.coe_zero]; positivity
    rw [chain, ih, ite_eq_left h]

/-- The first step is always up, from `0` to `1`. -/
theorem chain_one (ω : ℕ → unitInterval) : chain ω 1 = 1 := by
  have h : (ω 0 : ℝ) ≤ (((0 : ℕ) : ℝ) + 2) / (2 * ((0 : ℕ) : ℝ) + 2) := by
    norm_num; exact (ω 0).2.2
  have e : chain ω 0 = 0 := rfl
  rw [chain, e, ite_eq_left h]

theorem chain_fails (ω : ℕ → unitInterval) : chain ω 1 ≠ 0 := by rw [chain_one]; norm_num

theorem chain_two (ω : ℕ → unitInterval) : chain ω 2 = 2 ↔ (ω 1 : ℝ) ≤ 3 / 4 := by
  rw [chain, chain_one]
  have e : (((1 : ℕ) : ℝ) + 2) / (2 * ((1 : ℕ) : ℝ) + 2) = 3 / 4 := by norm_num
  rw [e]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The chain moves from `1` to `2` with probability `3/4`. -/
theorem chain_law_two : driveLaw {ω | chain ω 2 = 2} = ENNReal.ofReal (3 / 4) := by
  have h : {ω : ℕ → unitInterval | chain ω 2 = 2} =
      Set.pi (({1} : Finset ℕ) : Set ℕ) (fun _ => {x : unitInterval | (x : ℝ) ≤ 3 / 4}) := by
    ext ω; simp [chain_two]
  rw [h, driveLaw, Measure.infinitePi_pi _ (fun i _ => measurableSet_le_coe _),
    Finset.prod_singleton, volume_le _ (by norm_num) (by norm_num)]

/-- The two copies of the chain are independent. -/
theorem pairLaw_test :
    pairLaw {p | chain p.1 2 = 2 ∧ chain p.2 2 = 2} = ENNReal.ofReal (9 / 16) := by
  have h : {p : (ℕ → unitInterval) × (ℕ → unitInterval) | chain p.1 2 = 2 ∧ chain p.2 2 = 2} =
      {ω | chain ω 2 = 2} ×ˢ {ω | chain ω 2 = 2} := rfl
  rw [h, pairLaw, Measure.prod_prod, chain_law_two, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem pairLaw_fails : pairLaw {p | chain p.1 2 = 2 ∧ chain p.2 2 = 2} ≠ 1 := by
  rw [pairLaw_test, Ne, ENNReal.ofReal_eq_one]; norm_num

/-! ### The sums and the correction -/

/-- On the path `0, 1, 2, …` with `u = 2` the sum is `1 + 1/2 + 1/4 + ⋯ = 2`. -/
theorem pathSum_test : pathSum 2 (fun _ => 0) = 2 := by
  unfold pathSum
  simp only [chain_up, zpow_neg, zpow_natCast, ← inv_pow]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem pathSum_fails : pathSum 2 (fun _ => 0) ≠ 1 := by rw [pathSum_test]; norm_num

theorem limitVar_test : limitVar 2 (fun _ => 0, fun _ => 0) = 3 := by
  simp only [limitVar, pathSum_test]; norm_num

theorem limitVar_fails : limitVar 2 (fun _ => 0, fun _ => 0) ≠ 4 := by
  rw [limitVar_test]; norm_num

theorem pathSum_eq_zero_or_one_le {u : ℝ} (hu : 1 < u) (ω : ℕ → unitInterval) :
    pathSum u ω = 0 ∨ 1 ≤ pathSum u ω := by
  by_cases h : Summable fun t : ℕ => u ^ (-(chain ω t : ℤ))
  · right
    have := h.le_tsum 0 (fun t _ => by positivity)
    have e : chain ω 0 = 0 := rfl
    rw [e] at this
    simpa [pathSum] using this
  · left; exact tsum_eq_zero_of_not_summable h

/-- For every pair of paths `log_u Z ≥ -1`, also when a series diverges and its `tsum` is `0`. -/
theorem neg_one_le_logb_limitVar {u : ℝ} (hu : 1 < u)
    (p : (ℕ → unitInterval) × (ℕ → unitInterval)) : -1 ≤ Real.logb u (limitVar u p) := by
  have hu0 : 0 < u := by linarith
  have hi : 0 < u⁻¹ := by positivity
  have hi1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.le
  have h2 : 0 ≤ pathSum u p.2 := tsum_nonneg fun t => by positivity
  have key : limitVar u p = 0 ∨ u⁻¹ ≤ limitVar u p := by
    unfold limitVar
    rcases pathSum_eq_zero_or_one_le hu p.1 with h1 | h1
    · rcases pathSum_eq_zero_or_one_le hu p.2 with h | h
      · left; simp [h1, h]
      · right; rw [h1]; nlinarith
    · right; nlinarith [mul_nonneg hi.le h2]
  rcases key with h | h
  · rw [h, Real.logb_zero]; norm_num
  · have h3 := Real.logb_le_logb_of_le hu hi h
    rwa [Real.logb_inv, Real.logb_self_eq_one hu] at h3

/-- At `s = 0` the correction is at most `1`, for every `u > 1`. -/
theorem correction_le {u : ℝ} (hu : 1 < u) : correction u 0 ≤ 1 := by
  unfold correction
  rw [sub_zero]
  by_cases h : Integrable (fun p => (⌈0 - Real.logb u (limitVar u p)⌉ : ℝ)) pairLaw
  · calc ∫ p, (⌈0 - Real.logb u (limitVar u p)⌉ : ℝ) ∂pairLaw
        ≤ ∫ _, (1 : ℝ) ∂pairLaw := by
          refine integral_mono h (integrable_const _) fun p => ?_
          have h1 : ⌈0 - Real.logb u (limitVar u p)⌉ ≤ 1 := by
            rw [Int.ceil_le]
            have := neg_one_le_logb_limitVar hu p
            push_cast
            linarith
          calc (⌈0 - Real.logb u (limitVar u p)⌉ : ℝ) ≤ ((1 : ℤ) : ℝ) := Int.cast_le.2 h1
            _ = 1 := Int.cast_one
      _ = 1 := by simp
  · rw [integral_undef h]; norm_num

theorem correction_fails : correction 2 0 ≠ 2 := by
  have h := correction_le (u := 2) (by norm_num)
  intro h2
  rw [h2] at h
  norm_num at h

/-- For `u = 1`, where `Real.logb` is `0` by convention, only the rounding remains. -/
theorem correction_one (s : ℝ) : correction 1 s = ⌈s⌉ - s := by
  simp [correction, Real.logb]

theorem correction_test : correction 1 (1 / 4) = 3 / 4 := by
  have h : ⌈(1 / 4 : ℝ)⌉ = 1 := by rw [Int.ceil_eq_iff]; norm_num
  rw [correction_one, h]; norm_num

/-- For the sawtooth `⌈s⌉ - s` of `u = 1` the Fourier coefficient at `m = 1` is `1/(2πi)`. This
fixes the sign convention of `harmonic`. -/
theorem harmonic_test : harmonic 1 1 = 1 / (2 * π * Complex.I) := by
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set c : ℂ := 2 * π * Complex.I with hcdef
  have h1 : harmonic 1 1 = ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * Complex.exp (-(c * s)) := by
    unfold harmonic
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h : ⌈s⌉ = 1 := by
      rw [Int.ceil_eq_iff]; push_cast; exact ⟨by linarith [hs.1], hs.2⟩
    simp only [correction_one, h, hcdef]
    push_cast
    ring_nf
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => -((1 - (s : ℂ)) / c) * Complex.exp (-(c * s)) + Complex.exp (-(c * s)) / c ^ 2)
      ((1 - (s : ℂ)) * Complex.exp (-(c * s))) s := by
    intro s _
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have he : HasDerivAt (fun s : ℝ => Complex.exp (-(c * s)))
        (Complex.exp (-(c * s)) * -(c * 1)) s := ((hs.const_mul c).neg).cexp
    have hl : HasDerivAt (fun s : ℝ => -((1 - (s : ℂ)) / c)) (-((0 - 1) / c)) s :=
      (((hasDerivAt_const s (1 : ℂ)).sub hs).div_const c).neg
    refine ((hl.mul he).add (he.div_const (c ^ 2))).congr_deriv ?_
    field_simp
    ring
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have e1 : Complex.exp (-c) = 1 := by
    rw [Complex.exp_neg, hcdef, Complex.exp_two_pi_mul_I, inv_one]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, neg_zero, Complex.exp_zero,
    e1]
  ring

theorem harmonic_fails : harmonic 1 1 ≠ 0 := by
  rw [harmonic_test]; simp [Real.pi_ne_zero]

/-! ### The entire functions and `Per` -/

/-- For every `u > 1` there are functions with the properties in `IsAlpha` and `IsBeta`. -/
theorem isAlpha_test {u : ℝ} (hu : 1 < u) : IsAlpha u (alphaFn u) := isAlpha_alphaFn hu

/-- The constant `1` is entire with value `1` at `0`, but does not satisfy the equation. -/
theorem isAlpha_fails : ¬ IsAlpha 2 (fun _ => 1) := by
  intro h
  have h1 := h.eqn 1
  have h2 : Complex.exp 1 = 1 := by linear_combination -h1 / 2
  have h3 : Real.exp 1 = 1 := by
    have h4 : ((Real.exp 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h2
    exact Complex.ofReal_injective h4
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

theorem isBeta_test {u : ℝ} (hu : 1 < u) : IsBeta u (alphaFn u) (betaFn u) := isBeta_betaFn hu

/-- With `α(z) = z` the zero function does not satisfy the equation for `β`. -/
theorem isBeta_fails : ¬ IsBeta 2 (fun z => z) (fun _ => 0) := by
  intro h
  have h1 := h.eqn 1
  norm_num at h1

/-- For `α(z) = z`, `β = 1` and `u = x = 2` the three parts of `Per` are `1`, `1/2` and `1/6`. -/
theorem per_test : per 2 (fun z => z) (fun _ => 1) 2 = 5 / 3 := by
  have hl : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hs : ∀ k : ℕ, 1 / ((((2 : ℝ) : ℂ) ^ k * ((2 : ℝ) : ℂ)) *
      (((2 : ℝ) : ℂ) ^ (k + 1) * ((2 : ℝ) : ℂ))) = (1 / 8) * (1 / 4 : ℂ) ^ k := by
    intro k
    have : (4 : ℂ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [one_div_pow, this]
    push_cast
    field_simp
    ring
  unfold per
  rw [hl, tsum_congr hs, tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
  norm_num

theorem per_fails : per 2 (fun z => z) (fun _ => 1) 2 ≠ 1 := by rw [per_test]; norm_num

theorem theta_test : theta (Real.exp 1) 3 = 6 * π := by
  rw [theta, Real.log_exp]; push_cast; ring

theorem theta_fails : theta 2 1 ≠ 0 := by
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp [theta, Real.pi_ne_zero, this]

end LumpSumPeriodicCorrectionNeverConstant.Sanity
