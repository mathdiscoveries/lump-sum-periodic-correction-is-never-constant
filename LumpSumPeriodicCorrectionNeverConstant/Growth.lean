/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Per

/-!
# Growth of the entire solutions

Let `u > 1` and `λ ≥ 0`. On a set closed under `z ↦ z/u` where `|e^z| ≤ e^{λ(u-1)|z|}`, both `|α|`
and `|β|` are at most a constant times a power of `1 + |z|` times `e^{λu(1+|z|)}`. With
`λ = 1/(u-1)` the set may be the whole plane, and with `λ = 0` it may be the closed left half plane.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem growth_step {D : Set ℂ} (hD : ∀ z ∈ D, z / u ∈ D) {l M : ℝ} (hl : 0 ≤ l) (hM : 0 ≤ M)
    (he : ∀ z ∈ D, ‖Complex.exp z‖ ≤ Real.exp (l * (u - 1) * ‖z‖))
    (hball : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖alphaFn u z‖ ≤ M ∧ ‖betaFn u z‖ ≤ M) (k : ℕ) :
    ∀ z ∈ D, ‖z‖ ≤ u ^ k → ‖alphaFn u z‖ ≤ 7 ^ k * M * Real.exp (l * u ^ k) ∧
      ‖betaFn u z‖ ≤ 7 ^ k * M * Real.exp (l * u ^ k) := by
  have hu0 : 0 < u := by linarith
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  induction k with
  | zero =>
    intro z _ hz
    rw [pow_zero] at hz
    have h1 : 1 ≤ Real.exp (l * u ^ 0) := Real.one_le_exp (by positivity)
    have h2 := hball z hz
    rw [pow_zero, one_mul]
    constructor <;> nlinarith
  | succ k ih =>
    intro z hz hzk
    set w := z / u with hw
    have hwD : w ∈ D := hD z hz
    have hzw : (u : ℂ) * w = z := by rw [hw]; field_simp
    have hdiv : ∀ v : ℂ, ‖v / (u : ℂ)‖ = ‖v‖ / u := fun v => by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    have hwk : ‖w‖ ≤ u ^ k := by
      rw [hw, hdiv, div_le_iff₀ hu0, ← pow_succ]; exact hzk
    have hwk' : ‖w / u‖ ≤ u ^ k := by
      rw [hdiv]; exact (div_le_self (norm_nonneg _) hu.le).trans hwk
    obtain ⟨a1, b1⟩ := ih w hwD hwk
    obtain ⟨a2, b2⟩ := ih (w / u) (hD w hwD) hwk'
    have ea := (isAlpha_alphaFn hu).eqn w
    have eb := (isBeta_betaFn hu).eqn w
    rw [hzw] at ea eb
    set X := 7 ^ k * M * Real.exp (l * u ^ (k + 1)) with hX
    set Y := 7 ^ k * M * Real.exp (l * u ^ k) with hY
    have hY0 : 0 ≤ Y := by positivity
    have hYX : Y ≤ X := by
      rw [hX, hY]
      have : u ^ k ≤ u ^ (k + 1) := pow_le_pow_right₀ hu.le (Nat.le_succ k)
      gcongr
    have hexp : ‖Complex.exp w‖ * Y ≤ X := by
      calc ‖Complex.exp w‖ * Y ≤ Real.exp (l * (u - 1) * u ^ k) * Y := by
            refine mul_le_mul_of_nonneg_right ((he w hwD).trans (Real.exp_le_exp.2 ?_)) hY0
            have : 0 ≤ l * (u - 1) := mul_nonneg hl (by linarith)
            gcongr
        _ = X := by
            rw [hX, hY, show l * u ^ (k + 1) = l * (u - 1) * u ^ k + l * u ^ k by rw [pow_succ]; ring,
              Real.exp_add]
            ring
    have hmul : ∀ v : ℂ, ‖v‖ ≤ Y → ‖2 * Complex.exp w * v‖ ≤ 2 * X := fun v hv => by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, mul_assoc]
      have := mul_le_mul_of_nonneg_left hv (norm_nonneg (Complex.exp w))
      linarith
    have hA : ‖alphaFn u z‖ ≤ 3 * X := by
      have e : alphaFn u z = 2 * Complex.exp w * alphaFn u w - alphaFn u (w / u) := by
        linear_combination ea
      rw [e]
      have := norm_sub_le (2 * Complex.exp w * alphaFn u w) (alphaFn u (w / u))
      have := hmul _ a1
      linarith
    have hB : ‖betaFn u z‖ ≤ 7 * X := by
      have e : betaFn u z = 2 * Complex.exp w * betaFn u w - betaFn u (w / u) -
          alphaFn u z + alphaFn u (w / u) := by linear_combination eb
      rw [e]
      have h1 := norm_add_le (2 * Complex.exp w * betaFn u w - betaFn u (w / u) - alphaFn u z)
        (alphaFn u (w / u))
      have h2 := norm_sub_le (2 * Complex.exp w * betaFn u w - betaFn u (w / u)) (alphaFn u z)
      have h3 := norm_sub_le (2 * Complex.exp w * betaFn u w) (betaFn u (w / u))
      have := hmul _ b1
      linarith
    have e7 : 7 ^ (k + 1) * M * Real.exp (l * u ^ (k + 1)) = 7 * X := by rw [hX, pow_succ]; ring
    rw [e7]
    exact ⟨hA.trans (by linarith), hB⟩

theorem growth {D : Set ℂ} (hD : ∀ z ∈ D, z / u ∈ D) {l : ℝ} (hl : 0 ≤ l)
    (he : ∀ z ∈ D, ‖Complex.exp z‖ ≤ Real.exp (l * (u - 1) * ‖z‖)) :
    ∃ (M : ℝ) (p : ℕ), 0 ≤ M ∧ ∀ z ∈ D,
      ‖alphaFn u z‖ ≤ M * (1 + ‖z‖) ^ p * Real.exp (l * u * (1 + ‖z‖)) ∧
      ‖betaFn u z‖ ≤ M * (1 + ‖z‖) ^ p * Real.exp (l * u * (1 + ‖z‖)) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨M₁, h₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (isAlpha_alphaFn hu).entire.continuous.continuousOn
  obtain ⟨M₂, h₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (isBeta_betaFn hu).entire.continuous.continuousOn
  set M := max M₁ M₂ with hMdef
  have hball : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖alphaFn u z‖ ≤ M ∧ ‖betaFn u z‖ ≤ M := fun z hz =>
    ⟨(h₁ z (by simpa using hz)).trans (le_max_left _ _),
      (h₂ z (by simpa using hz)).trans (le_max_right _ _)⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hball 0 (by simp)).1
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt 7 hu
  refine ⟨7 * M, p, by positivity, fun z hz => ?_⟩
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k : ℕ, ‖z‖ ≤ u ^ k ∧ (7 : ℝ) ^ k ≤ 7 * (1 + ‖z‖) ^ p ∧
      u ^ k ≤ u * (1 + ‖z‖) := by
    have hz0 := norm_nonneg z
    rcases le_total ‖z‖ 1 with h | h
    · refine ⟨0, by simpa using h, ?_, ?_⟩
      · have : 1 ≤ (1 + ‖z‖) ^ p := one_le_pow₀ (by linarith)
        rw [pow_zero]; linarith
      · rw [pow_zero]; nlinarith
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h hu
      refine ⟨n + 1, hn2.le, ?_, ?_⟩
      · have : (7 : ℝ) ^ n ≤ (1 + ‖z‖) ^ p := by
          calc (7 : ℝ) ^ n ≤ (u ^ p) ^ n := by gcongr
            _ = (u ^ n) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (1 + ‖z‖) ^ p := by gcongr; linarith
        rw [pow_succ]; linarith
      · rw [pow_succ]; nlinarith
  have h := growth_step hu hD hl hM he hball k z hz hk1
  have hb : 7 ^ k * M * Real.exp (l * u ^ k) ≤
      7 * M * (1 + ‖z‖) ^ p * Real.exp (l * u * (1 + ‖z‖)) := by
    have h1 : Real.exp (l * u ^ k) ≤ Real.exp (l * u * (1 + ‖z‖)) := by
      apply Real.exp_le_exp.2
      rw [mul_assoc]; gcongr
    calc 7 ^ k * M * Real.exp (l * u ^ k) ≤
        7 * (1 + ‖z‖) ^ p * M * Real.exp (l * u * (1 + ‖z‖)) := by gcongr
      _ = _ := by ring
  exact ⟨h.1.trans hb, h.2.trans hb⟩

/-- The bound on the whole plane. -/
theorem growth_univ : ∃ (M : ℝ) (p : ℕ) (l : ℝ), 0 ≤ M ∧ 0 ≤ l ∧ ∀ z : ℂ,
    ‖alphaFn u z‖ ≤ M * (1 + ‖z‖) ^ p * Real.exp (l * (1 + ‖z‖)) ∧
    ‖betaFn u z‖ ≤ M * (1 + ‖z‖) ^ p * Real.exp (l * (1 + ‖z‖)) := by
  have hu1 : 0 < u - 1 := by linarith
  obtain ⟨M, p, hM, h⟩ := growth hu (D := Set.univ) (fun _ _ => trivial)
    (l := (u - 1)⁻¹) (by positivity) (fun z _ => by
      rw [inv_mul_cancel₀ hu1.ne', one_mul, Complex.norm_exp]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  exact ⟨M, p, (u - 1)⁻¹ * u, hM, by positivity, fun z => h z trivial⟩

/-- The bound on the closed left half plane. -/
theorem growth_left : ∃ (M : ℝ) (p : ℕ), 0 ≤ M ∧ ∀ z : ℂ, z.re ≤ 0 →
    ‖alphaFn u z‖ ≤ M * (1 + ‖z‖) ^ p ∧ ‖betaFn u z‖ ≤ M * (1 + ‖z‖) ^ p := by
  have hu0 : 0 < u := by linarith
  obtain ⟨M, p, hM, h⟩ := growth hu (D := {z : ℂ | z.re ≤ 0}) (fun z hz => by
      have hz : z.re ≤ 0 := hz
      change (z / (u : ℂ)).re ≤ 0
      rw [Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg hz hu0.le)
    (l := 0) le_rfl (fun z hz => by
      have hz : z.re ≤ 0 := hz
      rw [zero_mul, zero_mul, Complex.norm_exp]
      exact Real.exp_le_exp.2 hz)
  refine ⟨M, p, hM, fun z hz => ?_⟩
  simpa using h z hz

end

end LumpSumPeriodicCorrectionNeverConstant
