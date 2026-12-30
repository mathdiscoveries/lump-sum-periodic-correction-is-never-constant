/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Entire solutions of the two equations

For `u > 1` the equations of `IsAlpha` and `IsBeta` become recursions for Taylor coefficients. The
divisor at the index `n ≥ 1` is `u^n + u^{-n} - 2`, which is positive and tends to infinity. Hence
the coefficients decay faster than every geometric sequence, and the power series are entire
solutions.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology

/-- The divisor `u^n + u^{-n} - 2` of the recursion. -/
noncomputable def divisor (u : ℝ) (n : ℕ) : ℝ := u ^ n + u⁻¹ ^ n - 2

theorem divisor_pos {u : ℝ} (hu : 1 < u) {n : ℕ} (hn : n ≠ 0) : 0 < divisor u n := by
  have h1 : 1 < u ^ n := one_lt_pow₀ hu hn
  have h0 : 0 < u ^ n := by positivity
  have : divisor u n = (u ^ n - 1) ^ 2 / u ^ n := by
    unfold divisor; rw [inv_pow]; field_simp; ring
  rw [this]
  have : 0 < u ^ n - 1 := by linarith
  positivity

theorem tendsto_divisor {u : ℝ} (hu : 1 < u) : Tendsto (divisor u) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n => u ^ n + (-2)) (fun n => ?_)
    (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt hu))
  have : 0 ≤ u⁻¹ ^ n := by positivity
  unfold divisor; linarith

/-- The sequence with `x 0 = x₀` and
`(u^n + u^{-n} - 2) x n = 2 ∑_{k<n} x k / (n-k)! - g n` for `n ≥ 1`. -/
noncomputable def recSeq (u x₀ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => (2 * ∑ k : Fin (n + 1), recSeq u x₀ g k / ((n + 1 - k : ℕ).factorial : ℝ) - g (n + 1)) /
      divisor u (n + 1)
  decreasing_by exact k.2

theorem recSeq_eq {u : ℝ} (hu : 1 < u) (x₀ : ℝ) {g : ℕ → ℝ} (hg : g 0 = 0) (n : ℕ) :
    (u ^ n + u⁻¹ ^ n) * recSeq u x₀ g n + g n =
      2 * ∑ k ∈ Finset.range (n + 1), recSeq u x₀ g k / ((n - k).factorial : ℝ) := by
  rcases n with _ | n
  · simp only [pow_zero, hg, zero_add, Finset.sum_range_one, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, div_one]
    ring
  · have hd := (divisor_pos hu (Nat.succ_ne_zero n)).ne'
    have h : divisor u (n + 1) * recSeq u x₀ g (n + 1) =
        2 * ∑ k ∈ Finset.range (n + 1), recSeq u x₀ g k / ((n + 1 - k).factorial : ℝ)
          - g (n + 1) := by
      rw [recSeq, mul_div_cancel₀ _ hd, Finset.sum_range]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
    unfold divisor at h
    linarith

/-- Fix one `R > 0`. If `|g n| R^n` is at most a constant times `divisor u n` for all `n ≥ 1`, then
`|recSeq u x₀ g n| R^n` is bounded in `n`. -/
theorem recSeq_bound {u : ℝ} (hu : 1 < u) (x₀ : ℝ) (g : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hg : ∃ G, ∀ n, n ≠ 0 → |g n| * R ^ n ≤ G * divisor u n) :
    ∃ K, ∀ n, |recSeq u x₀ g n| * R ^ n ≤ K := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_divisor hu).eventually_ge_atTop (4 * Real.exp R))
  set x := recSeq u x₀ g with hx
  have hS : 0 ≤ ∑ n ∈ Finset.range (n₀ + 1), |x n| * R ^ n := by positivity
  set K := ∑ n ∈ Finset.range (n₀ + 1), |x n| * R ^ n + 2 * |G| with hK
  refine ⟨K, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n (n₀ + 1) with hn | hn
    · have := Finset.single_le_sum (f := fun n => |x n| * R ^ n) (fun i _ => by positivity)
        (Finset.mem_range.2 hn)
      have hG0 := abs_nonneg G
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd : 0 < divisor u (m + 1) := divisor_pos hu (Nat.succ_ne_zero m)
      have hK0 : 0 ≤ K := by positivity
      have hterm : ∀ k ∈ Finset.range (m + 1),
          |x k| / ((m + 1 - k).factorial : ℝ) * R ^ (m + 1) ≤
            K * (R ^ (m + 1 - k) / ((m + 1 - k).factorial : ℝ)) := by
        intro k hk
        have hk' := Finset.mem_range.1 hk
        have e : R ^ (m + 1) = R ^ k * R ^ (m + 1 - k) := by
          rw [← pow_add]; congr 1; omega
        have := mul_le_mul_of_nonneg_right (ih k hk')
          (by positivity : 0 ≤ R ^ (m + 1 - k) / ((m + 1 - k).factorial : ℝ))
        calc _ = |x k| * R ^ k * (R ^ (m + 1 - k) / ((m + 1 - k).factorial : ℝ)) := by
              rw [e]; ring
          _ ≤ _ := this
      have hexp : ∑ k ∈ Finset.range (m + 1), R ^ (m + 1 - k) / ((m + 1 - k).factorial : ℝ) ≤
          Real.exp R := by
        have h1 := Finset.sum_range_reflect
          (fun j => R ^ (j + 1) / ((j + 1).factorial : ℝ)) (m + 1)
        have h2 : ∑ k ∈ Finset.range (m + 1), R ^ (m + 1 - k) / ((m + 1 - k).factorial : ℝ) =
            ∑ j ∈ Finset.range (m + 1), R ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          rw [← h1]
          refine Finset.sum_congr rfl fun k hk => ?_
          have : m + 1 - 1 - k + 1 = m + 1 - k := by
            have := Finset.mem_range.1 hk; omega
          rw [this]
        rw [h2]
        have h3 := Real.sum_le_exp_of_nonneg hR.le (m + 2)
        rw [Finset.sum_range_succ'] at h3
        have : (0 : ℝ) ≤ R ^ 0 / ((0 : ℕ).factorial : ℝ) := by positivity
        linarith
      have hrec : |x (m + 1)| * divisor u (m + 1) ≤
          2 * ∑ k ∈ Finset.range (m + 1), |x k| / ((m + 1 - k).factorial : ℝ) + |g (m + 1)| := by
        have : x (m + 1) * divisor u (m + 1) =
            2 * ∑ k ∈ Finset.range (m + 1), x k / ((m + 1 - k).factorial : ℝ) - g (m + 1) := by
          rw [hx, recSeq, div_mul_cancel₀ _ hd.ne', Finset.sum_range]
        rw [show |x (m + 1)| * divisor u (m + 1) = |x (m + 1) * divisor u (m + 1)| by
          rw [abs_mul, abs_of_pos hd], this]
        refine (abs_sub _ _).trans ?_
        gcongr
        rw [abs_mul, abs_two]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_div, Nat.abs_cast]
      have hsum : (∑ k ∈ Finset.range (m + 1), |x k| / ((m + 1 - k).factorial : ℝ)) *
          R ^ (m + 1) ≤ K * Real.exp R := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        gcongr
      have hfinal : |x (m + 1)| * R ^ (m + 1) * divisor u (m + 1) ≤ K * divisor u (m + 1) := by
        have hRp : 0 < R ^ (m + 1) := by positivity
        have h1 := mul_le_mul_of_nonneg_right hrec hRp.le
        have h2 := hG (m + 1) (Nat.succ_ne_zero m)
        have h3 := hn₀ (m + 1) (by omega)
        have h4 : G * divisor u (m + 1) ≤ |G| * divisor u (m + 1) := by
          gcongr; exact le_abs_self G
        have h5 : 2 * |G| ≤ K := by rw [hK]; linarith
        nlinarith
      exact le_of_mul_le_mul_right hfinal hd

/-- The sum of the power series with coefficients `a`. -/
noncomputable def powerSum (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * z ^ n

theorem summable_powerSum {a : ℕ → ℝ} (ha : ∀ R : ℝ, 0 < R → ∃ K, ∀ n, |a n| * R ^ n ≤ K)
    {r : ℝ} (hr : 0 ≤ r) : Summable fun n => |a n| * r ^ n := by
  obtain ⟨K, hK⟩ := ha (2 * (r + 1)) (by positivity)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_two).mul_left K)
  have h1 : |a n| * r ^ n ≤ |a n| * (r + 1) ^ n := by gcongr; linarith
  have h2 := hK n
  rw [mul_pow] at h2
  rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [show (0 : ℝ) < 2 ^ n by positivity]

theorem summable_norm_powerSum {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, 0 < R → ∃ K, ∀ n, |a n| * R ^ n ≤ K) (z : ℂ) :
    Summable fun n => ‖(a n : ℂ) * z ^ n‖ := by
  simpa [norm_mul, norm_pow, Complex.norm_real] using summable_powerSum ha (norm_nonneg z)

theorem differentiable_powerSum {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, 0 < R → ∃ K, ∀ n, |a n| * R ^ n ≤ K) : Differentiable ℂ (powerSum a) := by
  intro z
  have hR : 0 ≤ ‖z‖ + 1 := by positivity
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n (w : ℂ) => (a n : ℂ) * w ^ n) (U := Metric.ball 0 (‖z‖ + 1))
    (summable_powerSum ha hR) (fun n => by fun_prop) Metric.isOpen_ball
    (fun n w hw => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have : ‖w‖ ≤ ‖z‖ + 1 := (mem_ball_zero_iff.1 hw).le
      gcongr)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem powerSum_zero (a : ℕ → ℝ) : powerSum a 0 = a 0 := by
  unfold powerSum
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

/-- The recursion for the coefficients gives the equation for the sum. -/
theorem powerSum_eqn {u : ℝ} (hu : 1 < u) (x₀ : ℝ) {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (ha : ∀ R : ℝ, 0 < R → ∃ K, ∀ n, |recSeq u x₀ g n| * R ^ n ≤ K)
    (hgs : ∀ z : ℂ, Summable fun n => (g n : ℂ) * z ^ n) (z : ℂ) :
    powerSum (recSeq u x₀ g) (u * z) + powerSum (recSeq u x₀ g) (z / u) + powerSum g z =
      2 * Complex.exp z * powerSum (recSeq u x₀ g) z := by
  set x := recSeq u x₀ g with hx
  have s1 := (summable_norm_powerSum ha (u * z)).of_norm
  have s2 := (summable_norm_powerSum ha (z / u)).of_norm
  have s3 := summable_norm_powerSum ha z
  have se : Summable fun n : ℕ => ‖z ^ n / (n.factorial : ℂ)‖ :=
    NormedSpace.norm_expSeries_div_summable z
  have hexp : Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s3 se
  rw [mul_assoc, mul_comm (Complex.exp z), hexp]
  unfold powerSum
  rw [hprod, ← s1.tsum_add s2, ← (s1.add s2).tsum_add (hgs z), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have key := congrArg (fun r : ℝ => (r : ℂ) * z ^ n) (recSeq_eq hu x₀ hg0 n)
  push_cast at key
  have e : 2 * ∑ k ∈ Finset.range n.succ,
      (x k : ℂ) * z ^ k * (z ^ (n - k) / ((n - k).factorial : ℂ)) =
      2 * (∑ k ∈ Finset.range (n + 1), (x k : ℂ) / ((n - k).factorial : ℂ)) * z ^ n := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have : z ^ n = z ^ k * z ^ (n - k) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hk; omega
    rw [this]; ring
  rw [e, ← key, mul_pow, div_pow, inv_pow]
  ring

/-- The Taylor coefficients of `α`. -/
noncomputable def alphaCoeff (u : ℝ) : ℕ → ℝ := recSeq u 1 fun _ => 0

/-- The Taylor coefficients of `β`. -/
noncomputable def betaCoeff (u : ℝ) : ℕ → ℝ :=
  recSeq u 0 fun n => alphaCoeff u n * (u ^ n - u⁻¹ ^ n)

theorem alphaCoeff_bound {u : ℝ} (hu : 1 < u) (R : ℝ) (hR : 0 < R) :
    ∃ K, ∀ n, |alphaCoeff u n| * R ^ n ≤ K :=
  recSeq_bound hu 1 _ hR ⟨0, fun n _ => by simp⟩

theorem betaCoeff_bound {u : ℝ} (hu : 1 < u) (R : ℝ) (hR : 0 < R) :
    ∃ K, ∀ n, |betaCoeff u n| * R ^ n ≤ K := by
  refine recSeq_bound hu 0 _ hR ?_
  obtain ⟨K, hK⟩ := alphaCoeff_bound hu (R * u) (by positivity)
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ |alphaCoeff u 0| * (R * u) ^ 0).trans (hK 0)
  -- the divisor is bounded below by its value at `1`
  have hd1 := divisor_pos hu one_ne_zero
  refine ⟨K / divisor u 1, fun n hn => ?_⟩
  have hu0 : (0 : ℝ) < u := by linarith
  have hmono : divisor u 1 ≤ divisor u n := by
    have h1 : u ≤ u ^ n := le_self_pow₀ hu.le hn
    have h2 : (0 : ℝ) < u ^ n := by positivity
    have : divisor u n - divisor u 1 = (u ^ n - u) * (1 - 1 / (u ^ n * u)) := by
      unfold divisor; rw [inv_pow]; field_simp; ring
    have h3 : 1 ≤ u ^ n * u := by nlinarith
    have h4 : 1 / (u ^ n * u) ≤ 1 := by rw [div_le_one (by positivity)]; exact h3
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4)
    linarith
  have habs : |u ^ n - u⁻¹ ^ n| ≤ u ^ n := by
    have h1 : 1 ≤ u ^ n := one_le_pow₀ hu.le
    have h2 : 0 ≤ u⁻¹ ^ n := by positivity
    have h3 : u⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hu.le)
    rw [abs_of_nonneg (by linarith)]; linarith
  calc |alphaCoeff u n * (u ^ n - u⁻¹ ^ n)| * R ^ n
      ≤ |alphaCoeff u n| * u ^ n * R ^ n := by rw [abs_mul]; gcongr
    _ = |alphaCoeff u n| * (R * u) ^ n := by rw [mul_pow]; ring
    _ ≤ K := hK n
    _ = K / divisor u 1 * divisor u 1 := by field_simp
    _ ≤ K / divisor u 1 * divisor u n := by gcongr

/-- The entire solution `α`. -/
noncomputable def alphaFn (u : ℝ) : ℂ → ℂ := powerSum (alphaCoeff u)

/-- The entire solution `β`. -/
noncomputable def betaFn (u : ℝ) : ℂ → ℂ := powerSum (betaCoeff u)

theorem isAlpha_alphaFn {u : ℝ} (hu : 1 < u) : IsAlpha u (alphaFn u) where
  entire := differentiable_powerSum (alphaCoeff_bound hu)
  zero := by rw [alphaFn, powerSum_zero]; simp [alphaCoeff, recSeq]
  eqn z := by
    have h := powerSum_eqn hu 1 (g := fun _ => 0) rfl (alphaCoeff_bound hu)
      (fun z => by simp) z
    have h0 : powerSum (fun _ => 0) z = 0 := by simp [powerSum]
    rw [h0, add_zero] at h
    exact h

theorem isBeta_betaFn {u : ℝ} (hu : 1 < u) : IsBeta u (alphaFn u) (betaFn u) where
  entire := differentiable_powerSum (betaCoeff_bound hu)
  zero := by rw [betaFn, powerSum_zero]; simp [betaCoeff, recSeq]
  eqn z := by
    have s1 := (summable_norm_powerSum (alphaCoeff_bound hu) (u * z)).of_norm
    have s2 := (summable_norm_powerSum (alphaCoeff_bound hu) (z / u)).of_norm
    have hterm : ∀ (z : ℂ) (n : ℕ),
        ((alphaCoeff u n * (u ^ n - u⁻¹ ^ n) : ℝ) : ℂ) * z ^ n =
          (alphaCoeff u n : ℂ) * (u * z) ^ n - (alphaCoeff u n : ℂ) * (z / u) ^ n := by
      intro z n
      push_cast
      rw [mul_pow, div_pow, inv_pow]
      ring
    have h := powerSum_eqn hu 0 (g := fun n => alphaCoeff u n * (u ^ n - u⁻¹ ^ n)) (by simp)
      (betaCoeff_bound hu) (fun z => by
        simp only [hterm]
        exact (summable_norm_powerSum (alphaCoeff_bound hu) (u * z)).of_norm.sub
          (summable_norm_powerSum (alphaCoeff_bound hu) (z / u)).of_norm) z
    have hg : powerSum (fun n => alphaCoeff u n * (u ^ n - u⁻¹ ^ n)) z =
        alphaFn u (u * z) - alphaFn u (z / u) := by
      unfold alphaFn powerSum
      rw [← s1.tsum_sub s2]
      exact tsum_congr (hterm z)
    rw [hg] at h
    change betaFn u (u * z) + betaFn u (z / u) + _ = _ * betaFn u z at h
    linear_combination h

end LumpSumPeriodicCorrectionNeverConstant
