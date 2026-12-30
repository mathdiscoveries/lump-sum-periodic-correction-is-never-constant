/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.CdfLimit
public import LumpSumPeriodicCorrectionNeverConstant.Correction
public import LumpSumPeriodicCorrectionNeverConstant.Walk
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The expansion of the win probability

Let `u > 1`. The win probability is a sum over the value `-d` of the minimum. Counting down from the
largest admissible `d`, the difference between the two sides of the normalized expansion is a series of
errors (`termErr`). Each error tends to `0`. A first moment bound and the tail bound for `Z` give a
convergent geometric series that dominates their absolute values.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology

section

variable {u : ℝ} (hu : 1 < u)
include hu

/-- The normalized distribution functions at the minimum `-d` converge to that of `Z` if `d → ∞` and
`(d+1)³ / √(N+1) → 0`, also at thresholds that converge. -/
theorem tendsto_lowProb {l : Filter ℕ} (hl : l ≤ atTop) {d : ℕ → ℕ} (hd : Tendsto d l atTop)
    (hd3 : Tendsto (fun N => ((d N : ℝ) + 1) ^ 3 / √((N : ℝ) + 1)) l (𝓝 0))
    {y : ℕ → ℝ} {y₀ : ℝ} (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun N => lowProb u N (d N) (y N) / stay N) l
      (𝓝 (pairLaw.real {p | limitVar u p < y₀})) := by
  have hu0 : 0 < u := by linarith
  have hr := inv_mem hu
  have hlap : ∀ m : ℕ, Tendsto (fun N => ∑ ω : Fin N → Bool,
      (lowInd (d N) ω / 2 ^ N / stay N) *
        Real.exp (-(m * addSum (unitWeight u) (d N + 1) ω))) l
      (𝓝 (∫ p, Real.exp (-(m * limitVar u p)) ∂pairLaw)) := by
    intro m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) ≤ m / u := by positivity
    obtain ⟨C₁, hC₁, h₁⟩ := (stationary hu hm0).damped_approx
    obtain ⟨C₂, hC₂, h₂⟩ := (stationary hu hm1).damped_approx
    have e : ∀ N, ∑ ω : Fin N → Bool, (lowInd (d N) ω / 2 ^ N / stay N) *
        Real.exp (-(m * addSum (unitWeight u) (d N + 1) ω)) =
        damped (lapWeight u m) N (d N + 1) / stay N -
          damped (lapWeight u (m / u)) N (d N) / stay N := by
      intro N
      rw [← sub_div, ← avg_lowInd_exp]
      unfold avg
      rw [Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have hmain : Tendsto (fun N => aR u (m * u⁻¹ ^ d N) * (1 / (aR u m * aR u (u * m)))) l
        (𝓝 (∫ p, Real.exp (-(m * limitVar u p)) ∂pairLaw)) := by
      rw [integral_exp_limitVar hu hm0]
      have h0 : Tendsto (fun N => (m : ℝ) * u⁻¹ ^ d N) l (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp hd).const_mul (m : ℝ)
      have h1 := ((continuous_aR hu).tendsto 0).comp h0
      rw [aR_zero hu] at h1
      simpa using h1.mul_const (1 / (aR u m * aR u (u * m)))
    have herr : Tendsto (fun N => (C₁ + C₂) * (((d N : ℝ) + 1) ^ 3 / √((N : ℝ) + 1))) l (𝓝 0) := by
      simpa using hd3.const_mul (C₁ + C₂)
    simp only [e]
    refine (tendsto_of_tendsto_of_dist hmain ?_)
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) herr
    have h3 := h₁ N (d N + 1)
    have h4 := h₂ N (d N)
    have h5 := lapSol_sub hu hm0 (d N)
    have hs : (0 : ℝ) < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h6 : C₂ * (d N : ℝ) ^ 3 / √((N : ℝ) + 1) ≤
        C₂ * ((d N : ℝ) + 1) ^ 3 / √((N : ℝ) + 1) := by
      gcongr; linarith
    push_cast at h3
    rw [Real.dist_eq, ← h5]
    rw [abs_le] at h3 h4 ⊢
    have e3 : (C₁ + C₂) * (((d N : ℝ) + 1) ^ 3 / √((N : ℝ) + 1)) =
      C₁ * ((d N : ℝ) + 1) ^ 3 / √((N : ℝ) + 1) + C₂ * ((d N : ℝ) + 1) ^ 3 / √((N : ℝ) + 1) := by
      ring
    rw [e3]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h := tendsto_cdf (l := l) (ι := fun N => Fin N → Bool)
    (c := fun N ω => lowInd (d N) ω / 2 ^ N / stay N)
    (I := fun N ω => addSum (unitWeight u) (d N + 1) ω)
    (fun N ω => div_nonneg (div_nonneg (lowInd_nonneg _ _) (by positivity)) (stay_nonneg N))
    (fun N ω => addSum_nonneg (unitWeight_nonneg hu) _ _) (measurable_limitVar hu)
    ((ae_one_lt hu).mono fun p hp => by linarith) hlap (limitVar_facts u hu).2.2.2 hy
  refine h.congr fun N => ?_
  unfold lowProb avg
  rw [Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem lowProb_le (N d : ℕ) (y : ℝ) : lowProb u N d y ≤ stay N := by
  refine le_trans ?_ (minProb_le N d)
  rw [← avg_lowInd]
  unfold lowProb
  refine avg_mono fun ω => ?_
  have := lowInd_nonneg d ω
  split_ifs <;> simp [this]

theorem le_lowProb (N d : ℕ) {y : ℝ} (hy : 0 < y) :
    minProb N d - moment (unitWeight u) N (d + 1) / y ≤ lowProb u N d y := by
  rw [← avg_lowInd, moment_eq_avg, div_eq_inv_mul, ← avg_const_mul, ← avg_sub]
  unfold lowProb
  refine avg_mono fun ω => ?_
  have h1 := lowInd_nonneg d ω
  have h2 := lowInd_le d ω
  have h3 := addSum_nonneg (unitWeight_nonneg hu) (d + 1) ω
  split_ifs with h
  · have : 0 ≤ y⁻¹ * (ind (d + 1) ω * addSum (unitWeight u) (d + 1) ω) := by
      have := ind_nonneg (d + 1) ω; positivity
    linarith
  · push Not at h
    have h4 : 1 ≤ y⁻¹ * addSum (unitWeight u) (d + 1) ω := by
      rw [← div_eq_inv_mul, one_le_div hy]; exact h
    have h5 : lowInd d ω * 1 ≤ ind (d + 1) ω * (y⁻¹ * addSum (unitWeight u) (d + 1) ω) :=
      mul_le_mul h2 h4 zero_le_one (h1.trans h2)
    linarith

/-- The number `(d+1)² u^{-d}` is at most the sum of the series `∑ i² u^{-(i-1)}`. -/
theorem sq_mul_pow_le (d : ℕ) : ((d : ℝ) + 1) ^ 2 * u⁻¹ ^ d ≤
    ∑' i : ℕ, (i : ℝ) * (u⁻¹ ^ (i - 1) * i) := by
  have hr := inv_mem hu
  have h := (summable_sq_mul_pow hu).le_tsum (d + 1) fun i _ => by
    have := hr.1; positivity
  rw [Nat.add_sub_cancel] at h
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  ring

/-- If `u^{d+k} ≤ N + 1` and `y ≥ u^k`, the normalized term at the minimum `-d` is at least
`1 - C u^{-k}`, with one constant `C` for all `N`, `d`, `k` and `y`. -/
theorem lowProb_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N d k : ℕ) (y : ℝ), u ^ (d + k) ≤ (N : ℝ) + 1 →
    u ^ k ≤ y → 1 - C * u⁻¹ ^ k ≤ lowProb u N d y / stay N := by
  have hu0 : 0 < u := by linarith
  have hr := inv_mem hu
  set S := ∑' i : ℕ, (i : ℝ) * (u⁻¹ ^ (i - 1) * i) with hS
  set A := 2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 with hA
  have hS0 : 0 ≤ S := tsum_nonneg fun i => by have := hr.1; positivity
  have hA0 : 0 ≤ A := by
    have := hr.1; have : 0 < 1 - u⁻¹ := by linarith [hr.2]
    positivity
  refine ⟨S + (A + 40 * S * (1 + S)), by positivity, fun N d k y hN hy => ?_⟩
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) < √((N : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hk : 0 < u ^ k := pow_pos hu0 k
  have hdk : 0 < u ^ (d + k) := pow_pos hu0 _
  have hrk : 0 < u⁻¹ ^ k := pow_pos hr.1 k
  have hrk1 : u⁻¹ ^ k ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  have hq := stay_pos N
  have h1 : ((d : ℝ) + 1) ^ 2 / (N + 1) ≤ S * u⁻¹ ^ k := by
    calc ((d : ℝ) + 1) ^ 2 / (N + 1) ≤ ((d : ℝ) + 1) ^ 2 / u ^ (d + k) := by gcongr
      _ = ((d : ℝ) + 1) ^ 2 * u⁻¹ ^ d * u⁻¹ ^ k := by
          rw [div_eq_mul_inv, ← inv_pow, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sq_mul_pow_le hu d) hrk.le
  have h2 : ((d : ℝ) + 1) / √((N : ℝ) + 1) ≤ 1 + S := by
    have h3 : (((d : ℝ) + 1) / √((N : ℝ) + 1)) ^ 2 ≤ S := by
      rw [div_pow, Real.sq_sqrt hn.le]
      refine h1.trans ?_
      nlinarith
    nlinarith [sq_nonneg (((d : ℝ) + 1) / √((N : ℝ) + 1) - 1),
      sq_nonneg (((d : ℝ) + 1) / √((N : ℝ) + 1))]
  have h3 : moment (unitWeight u) N (d + 1) ≤ stay N * (A + 40 * S * (1 + S)) := by
    refine (moment_le (g := green u) (unitWeight_nonneg hu) (summable_sq_mul_pow hu)
      (green_eqn hu) (green_nonneg hu) N (d + 1)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (green_le hu _) ?_) hq.le
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hS0)
  have h4 := le_lowProb hu N d (hk.trans_le hy)
  have h5 := le_minProb N d
  have hD : 0 ≤ A + 40 * S * (1 + S) := by positivity
  have h6 : moment (unitWeight u) N (d + 1) / y ≤
      stay N * (A + 40 * S * (1 + S)) * u⁻¹ ^ k := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div₀ (mul_nonneg hq.le hD) h3 hk hy
  rw [le_div_iff₀ hq]
  have h7 : stay N * (((d : ℝ) + 1) ^ 2 / (N + 1)) ≤ stay N * (S * u⁻¹ ^ k) :=
    mul_le_mul_of_nonneg_left h1 hq.le
  linarith

omit hu in
/-- The number `⌈log_u (N+1)⌉`. A win with `n = N + 1` dates needs a minimum `-d` with `d` below it. -/
noncomputable def depth (u : ℝ) (N : ℕ) : ℕ := ⌈Real.logb u ((N : ℝ) + 1)⌉₊

omit hu in
/-- For `n = N + 1 ≥ 2`, the distance from `log_u n` down to the last integer strictly below it. -/
noncomputable def frac (u : ℝ) (N : ℕ) : ℝ := Real.logb u ((N : ℝ) + 1) - depth u N + 1

theorem tendsto_logb_succ : Tendsto (fun N : ℕ => Real.logb u ((N : ℝ) + 1)) atTop atTop :=
  (Real.tendsto_logb_atTop hu).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem tendsto_depth : Tendsto (depth u) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_logb_succ hu)

theorem frac_mem {N : ℕ} (hN : 1 ≤ N) : 0 < frac u N ∧ frac u N ≤ 1 := by
  have hL : 0 < Real.logb u ((N : ℝ) + 1) := by
    apply Real.logb_pos hu
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 := Nat.le_ceil (Real.logb u ((N : ℝ) + 1))
  have h2 := Nat.ceil_lt_add_one hL.le
  unfold frac depth
  constructor <;> linarith

theorem rpow_logb_succ (N : ℕ) : u ^ Real.logb u ((N : ℝ) + 1) = (N : ℝ) + 1 :=
  Real.rpow_logb (by linarith) hu.ne' (by positivity)

theorem pow_depth_le {N j : ℕ} (hN : 1 ≤ N) (hj : j + 1 ≤ depth u N) : u ^ j ≤ (N : ℝ) + 1 := by
  rw [← rpow_logb_succ hu N, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hu.le ?_
  have h := (frac_mem hu hN).1
  have : (j : ℝ) + 1 ≤ depth u N := by exact_mod_cast hj
  unfold frac at h
  linarith

theorem threshold_eq {N k : ℕ} (hk : k < depth u N) :
    ((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k) = u ^ (frac u N + k) := by
  have hu0 : 0 < u := by linarith
  have e : ((depth u N - 1 - k : ℕ) : ℝ) = (depth u N : ℝ) - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  rw [inv_pow, ← Real.rpow_natCast, e, ← Real.rpow_neg hu0.le]
  nth_rewrite 1 [← rpow_logb_succ hu N]
  rw [← Real.rpow_add hu0]
  congr 1; unfold frac; ring

theorem correction_frac (N : ℕ) :
    correction u (frac u N) = correction u (Real.logb u ((N : ℝ) + 1)) := by
  have h := (periodic_correction hu).int_mul ((1 : ℤ) - depth u N) (Real.logb u ((N : ℝ) + 1))
  rw [← h]
  congr 1
  unfold frac; push_cast; ring

/-- The error of the term at distance `k`. -/
noncomputable def termErr (u : ℝ) (N k : ℕ) : ℝ :=
  (if k < depth u N then
    lowProb u N (depth u N - 1 - k) (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k)) / stay N - 1
    else 0) + pairLaw.real {p | u ^ (frac u N + k) ≤ limitVar u p}

theorem hasSum_termErr {N : ℕ} (hN : 1 ≤ N) : HasSum (termErr u N)
    (winProbAt u ((N + 1 : ℕ) : ℝ) (N + 1) / stay N - (Real.logb u ((N + 1 : ℕ) : ℝ) +
      correction u (Real.logb u ((N + 1 : ℕ) : ℝ)))) := by
  have hf := frac_mem hu hN
  have h1 := tail_hasSum hu hf.1 hf.2
  have h2 : HasSum (fun k => if k < depth u N then
      lowProb u N (depth u N - 1 - k) (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k)) / stay N - 1
      else 0) (∑ k ∈ Finset.range (depth u N), (if k < depth u N then
      lowProb u N (depth u N - 1 - k) (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k)) / stay N - 1
      else 0)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp [hk]
  have h3 := h2.add h1
  unfold termErr
  convert h3 using 1
  have hx : ((N + 1 : ℕ) : ℝ) ≤ u ^ depth u N := by
    push_cast
    rw [← rpow_logb_succ hu N, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu.le (Nat.le_ceil _)
  rw [winProbAt_eq hu N (depth u N) hx, correction_frac hu]
  have hsum : ∑ k ∈ Finset.range (depth u N), (if k < depth u N then
      lowProb u N (depth u N - 1 - k) (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k)) / stay N - 1
      else 0) = (∑ d ∈ Finset.range (depth u N),
        lowProb u N d (((N : ℝ) + 1) * u⁻¹ ^ d)) / stay N - depth u N := by
    rw [Finset.sum_congr rfl (g := fun k => lowProb u N (depth u N - 1 - k)
      (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k)) / stay N - 1) (fun k hk => by
        rw [ite_eq_left (Finset.mem_range.1 hk)])]
    rw [Finset.sum_range_reflect (fun d => lowProb u N d (((N : ℝ) + 1) * u⁻¹ ^ d) / stay N - 1),
      Finset.sum_sub_distrib, Finset.sum_div]
    simp
  rw [hsum]
  push_cast
  unfold frac
  ring

theorem termErr_bound : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ k, ‖termErr u N k‖ ≤ C * u⁻¹ ^ k := by
  have hr := inv_mem hu
  obtain ⟨C, hC, h⟩ := lowProb_lower hu
  refine ⟨C + ∫ p, limitVar u p ∂pairLaw, fun N hN k => ?_⟩
  have hrk : 0 < u⁻¹ ^ k := pow_pos hr.1 k
  have hf := frac_mem hu hN
  have h1 := tail_le hu hf.1 k
  have h2 : 0 ≤ pairLaw.real {p | u ^ (frac u N + k) ≤ limitVar u p} := measureReal_nonneg
  unfold termErr
  rw [Real.norm_eq_abs, abs_le, add_mul]
  have hCk : 0 ≤ C * u⁻¹ ^ k := by positivity
  split_ifs with hk
  · have h3 := h N (depth u N - 1 - k) k (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k))
      (pow_depth_le hu hN (by omega)) (by
        rw [threshold_eq hu hk, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith))
    have h4 : lowProb u N (depth u N - 1 - k)
        (((N : ℝ) + 1) * u⁻¹ ^ (depth u N - 1 - k)) / stay N ≤ 1 := by
      rw [div_le_one (stay_pos N)]; exact lowProb_le hu _ _ _
    constructor <;> linarith
  · constructor <;> linarith

theorem tendsto_termErr (k : ℕ) : Tendsto (fun N => termErr u N k) atTop (𝓝 0) := by
  have hu0 : 0 < u := by linarith
  have hr := inv_mem hu
  rw [tendsto_iff_ultrafilter]
  intro g hg
  have hK := tendsto_depth hu
  have hev : ∀ᶠ N in (g : Filter ℕ), 1 ≤ N ∧ k < depth u N :=
    ((eventually_ge_atTop 1).and (hK.eventually_gt_atTop k)).filter_mono hg
  -- the phases `frac u N`, in `(0, 1]` for `N ≥ 1`, converge along the ultrafilter
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (frac u) g (𝓝 θ) := by
    have h := isCompact_Icc.ultrafilter_le_nhds (g.map (frac u)) (s := Set.Icc (0 : ℝ) 1) (by
      rw [le_principal_iff]
      exact hev.mono fun N hN => ⟨(frac_mem hu hN.1).1.le, (frac_mem hu hN.1).2⟩)
    exact h
  have hy : Tendsto (fun N => u ^ (frac u N + k)) g (𝓝 (u ^ (θ + k))) :=
    ((Real.continuous_const_rpow hu0.ne').tendsto _).comp (hθ.add_const _)
  have hd : Tendsto (fun N => depth u N - 1 - k) (g : Filter ℕ) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(hK.eventually_ge_atTop (b + 1 + k)).filter_mono hg] with N hN
    omega
  have hd3 : Tendsto (fun N => (((depth u N - 1 - k : ℕ) : ℝ) + 1) ^ 3 / √((N : ℝ) + 1)) g
      (𝓝 0) := by
    have hs : 1 < √u := by rw [Real.lt_sqrt zero_le_one]; simpa using hu
    have hs0 : 0 < √u := by linarith
    have h1 : Tendsto (fun K : ℕ => √u * ((K : ℝ) ^ 3 * (√u)⁻¹ ^ K)) atTop (𝓝 0) := by
      have := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
        (show |(√u)⁻¹| < 1 by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hs)
      simpa using this.const_mul (√u)
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
      ((h1.comp hK).mono_left hg)
    filter_upwards [hev] with N ⟨hN, hk⟩
    have h2 : √u ^ (depth u N - 1) ≤ √((N : ℝ) + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hu0.le]
      exact pow_depth_le hu hN (by omega)
    have h3 : ((depth u N - 1 - k : ℕ) : ℝ) + 1 ≤ depth u N := by
      have : (depth u N - 1 - k) + 1 ≤ depth u N := by omega
      exact_mod_cast this
    simp only [Function.comp_apply]
    calc (((depth u N - 1 - k : ℕ) : ℝ) + 1) ^ 3 / √((N : ℝ) + 1)
        ≤ (depth u N : ℝ) ^ 3 / √u ^ (depth u N - 1) := by gcongr
      _ = _ := by
        obtain ⟨K, hK'⟩ : ∃ K, depth u N = K + 1 := ⟨depth u N - 1, by omega⟩
        rw [hK', Nat.add_sub_cancel, inv_pow, pow_succ (√u)]
        field_simp
  have h := tendsto_lowProb hu hg hd hd3 hy
  have hF : Tendsto (fun N => pairLaw.real {p | limitVar u p < u ^ (frac u N + k)}) g
      (𝓝 (pairLaw.real {p | limitVar u p < u ^ (θ + k)})) := by
    exact tendsto_realCdf (measurable_limitVar hu) (limitVar_facts u hu).2.2.2 hy
  have hfin := h.sub hF
  rw [sub_self] at hfin
  refine hfin.congr' ?_
  filter_upwards [hev] with N ⟨hN, hk⟩
  unfold termErr
  rw [ite_eq_left hk, threshold_eq hu hk]
  have hc : pairLaw.real {p | u ^ (frac u N + k) ≤ limitVar u p} =
      1 - pairLaw.real {p | limitVar u p < u ^ (frac u N + k)} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_lt (measurable_limitVar hu) measurable_const)]
    congr 1; ext p; simp
  rw [hc]; ring

theorem expansion_stay : Tendsto (fun N : ℕ => winProbAt u ((N + 1 : ℕ) : ℝ) (N + 1) / stay N -
    (Real.logb u ((N + 1 : ℕ) : ℝ) + correction u (Real.logb u ((N + 1 : ℕ) : ℝ)))) atTop
    (𝓝 0) := by
  have hr := inv_mem hu
  obtain ⟨C, hC⟩ := termErr_bound hu
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := termErr u) (g := fun _ => 0)
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left C) (tendsto_termErr hu)
    ((eventually_ge_atTop 1).mono fun N hN => hC N hN)
  rw [tsum_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN using (hasSum_termErr hu hN).tsum_eq

end

theorem centralWeight_succ (N : ℕ) : centralWeight (N + 1) = stay N := by
  rw [stay_eq_choose, centralWeight, Nat.add_sub_cancel]

/-- For `u > 1`, `p_n / b_n = log_u n + H_u(log_u n) + o(1)` as `n → ∞` through all integers. -/
theorem win_probability_expansion (u : ℝ) (hu : 1 < u) :
    Tendsto (fun n : ℕ => winProbAt u n n / centralWeight n
      - (Real.logb u n + correction u (Real.logb u n))) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [centralWeight_succ] using expansion_stay hu

end LumpSumPeriodicCorrectionNeverConstant
