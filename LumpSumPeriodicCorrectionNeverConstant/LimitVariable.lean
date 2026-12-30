/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Chain
public import LumpSumPeriodicCorrectionNeverConstant.Kernel
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The limit variable `Z`

Let `u > 1`. The expected sum along the chain is an explicit potential, by the one-step formula. Hence
the series converges almost surely. That `Z` has no atoms follows from a two-step argument: from a
state `i ≥ 1` the chain returns to `i` after two steps through `i + 1` or through `i - 1`, each with
probability `1/4`, and the two ways add different amounts to the sum.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The sum `∑_t u^{-Y_t}` in `[0, ∞]` for the chain started at `i`. -/
noncomputable def sumE (u : ℝ) (i : ℕ) (ω : ℕ → unitInterval) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (u ^ (-(chainFrom i ω t : ℤ)))

/-- The real sum `∑_t u^{-Y_t}` for the chain started at `i`. -/
noncomputable def pathSumFrom (u : ℝ) (i : ℕ) (ω : ℕ → unitInterval) : ℝ :=
  ∑' t : ℕ, u ^ (-(chainFrom i ω t : ℤ))

theorem pathSum_eq (u : ℝ) (ω : ℕ → unitInterval) : pathSum u ω = pathSumFrom u 0 ω := by
  simp only [pathSum, pathSumFrom, chain_eq_chainFrom]

theorem measurable_term (u : ℝ) (i t : ℕ) :
    Measurable fun ω => u ^ (-(chainFrom i ω t : ℤ)) :=
  (measurable_from_top (f := fun j : ℕ => u ^ (-(j : ℤ)))).comp (measurable_chainFrom i t)

theorem measurable_sumE (u : ℝ) (i : ℕ) : Measurable (sumE u i) :=
  Measurable.ennreal_tsum fun t => (measurable_term u i t).ennreal_ofReal

theorem sumE_step (u : ℝ) (i : ℕ) (ω : ℕ → unitInterval) :
    sumE u i ω = ENNReal.ofReal (u ^ (-(i : ℤ))) + sumE u (move i (ω 0)) (shift ω) := by
  unfold sumE
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [chainFrom_succ]
  rfl

section

variable {u : ℝ} (hu : 1 < u)
include hu

theorem term_nonneg (j : ℕ) : 0 ≤ u ^ (-(j : ℤ)) := zpow_nonneg (by linarith) _

theorem pathSumFrom_eq (i : ℕ) (ω : ℕ → unitInterval) :
    pathSumFrom u i ω = (sumE u i ω).toReal := by
  unfold sumE pathSumFrom
  rw [ENNReal.tsum_toReal_eq fun t => ENNReal.ofReal_ne_top]
  exact tsum_congr fun t => (ENNReal.toReal_ofReal (term_nonneg hu _)).symm

theorem measurable_pathSumFrom (i : ℕ) : Measurable (pathSumFrom u i) := by
  rw [show pathSumFrom u i = fun ω => (sumE u i ω).toReal from funext (pathSumFrom_eq hu i)]
  exact (measurable_sumE u i).ennreal_toReal

theorem summable_of_ne_top {i : ℕ} {ω : ℕ → unitInterval} (h : sumE u i ω ≠ ∞) :
    Summable fun t : ℕ => u ^ (-(chainFrom i ω t : ℤ)) := by
  have := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_ofReal (term_nonneg hu _)] using this

omit hu in
/-- The potential `g(k) = a - (a + b k) r^k` with `r = 1/u`, `a = 2(1+r)/(1-r)³`, `b = 2/(1-r)²`. -/
noncomputable def green (u : ℝ) (k : ℕ) : ℝ :=
  2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 -
    (2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 + 2 / (1 - u⁻¹) ^ 2 * k) * u⁻¹ ^ k

theorem inv_mem : 0 < u⁻¹ ∧ u⁻¹ < 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ hu⟩

theorem green_eqn (k : ℕ) : killStep (green u) k + u⁻¹ ^ (k - 1) * k = green u k := by
  obtain ⟨h0, h1⟩ := inv_mem hu
  set r := u⁻¹ with hr
  have h2 : (1 - r) ≠ 0 := by linarith
  rcases k with _ | k
  · simp [killStep, green]
  · rw [killStep_succ, Nat.add_sub_cancel]
    simp only [green, ← hr]
    push_cast
    field_simp
    ring

theorem green_nonneg (k : ℕ) : 0 ≤ green u k := by
  obtain ⟨h0, h1⟩ := inv_mem hu
  set r := u⁻¹ with hr
  have h2 : 0 < 1 - r := by linarith
  have h3 : (1 + (k : ℝ) * (r⁻¹ - 1)) ≤ r⁻¹ ^ k := by
    have := one_add_mul_le_pow (a := r⁻¹ - 1) (by have : 0 < r⁻¹ := by positivity
                                                  nlinarith) k
    simpa using this
  have h4 : 1 - r ≤ r⁻¹ - 1 := by
    have h5 : r * r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
    have : r⁻¹ - 1 - (1 - r) = (1 - r) ^ 2 * r⁻¹ := by field_simp
    have h6 : 0 ≤ (1 - r) ^ 2 * r⁻¹ := by positivity
    linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h5 : (1 + r) + (1 - r) * k ≤ (1 + r) * r⁻¹ ^ k := by
    have h6 : (1 - r) * k ≤ (1 + r) * (k * (r⁻¹ - 1)) := by
      have : (1 - r) * k ≤ k * (r⁻¹ - 1) := by nlinarith
      have h7 : 0 ≤ (k : ℝ) * (r⁻¹ - 1) := by nlinarith
      nlinarith
    nlinarith
  have hrk : 0 < r ^ k := by positivity
  have h7 : ((1 + r) + (1 - r) * k) * r ^ k ≤ 1 + r := by
    have := mul_le_mul_of_nonneg_right h5 hrk.le
    rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0.ne', one_pow, mul_one] at this
  have e : green u k = 2 / (1 - r) ^ 3 * ((1 + r) - ((1 + r) + (1 - r) * k) * r ^ k) := by
    simp only [green, ← hr]
    field_simp
  rw [e]
  have := sub_nonneg.2 h7
  positivity

theorem green_le (k : ℕ) : green u k ≤ 2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 := by
  obtain ⟨h0, h1⟩ := inv_mem hu
  have h2 : 0 < 1 - u⁻¹ := by linarith
  unfold green
  have : 0 ≤ (2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 + 2 / (1 - u⁻¹) ^ 2 * k) * u⁻¹ ^ k := by positivity
  linarith

omit hu in
theorem term_eq_pow (u : ℝ) (j : ℕ) : u ^ (-(j : ℤ)) = u⁻¹ ^ j := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- The quotient `g(i+1) / (i+1)` solves the one-step equation of the expected sum. -/
theorem green_step (i : ℕ) : green u (i + 1) / (i + 1) = u ^ (-(i : ℤ)) +
    (upP i * (green u (i + 1 + 1) / ((i + 1 : ℕ) + 1)) +
      downP i * (green u (i - 1 + 1) / ((i - 1 : ℕ) + 1))) := by
  have h := green_eqn hu (i + 1)
  rw [killStep_succ, Nat.add_sub_cancel] at h
  rw [term_eq_pow]
  push_cast at h ⊢
  have h2 : downP i * (green u (i - 1 + 1) / ((i - 1 : ℕ) + 1)) = green u i / (2 * i + 2) := by
    rcases i with _ | i
    · simp [downP, green]
    · unfold downP; rw [Nat.add_sub_cancel]; push_cast; field_simp
  rw [h2, ← h]
  unfold upP
  field_simp
  ring

theorem lintegral_sumE_le (i : ℕ) :
    ∫⁻ ω, sumE u i ω ∂driveLaw ≤ ENNReal.ofReal (green u (i + 1) / (i + 1)) := by
  unfold sumE
  rw [lintegral_tsum fun t => (measurable_term u i t).ennreal_ofReal.aemeasurable]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∀ t, ∫⁻ ω, ENNReal.ofReal (u ^ (-(chainFrom i ω (t + 1) : ℤ))) ∂driveLaw =
        ENNReal.ofReal (upP i) *
          ∫⁻ ω, ENNReal.ofReal (u ^ (-(chainFrom (i + 1) ω t : ℤ))) ∂driveLaw +
        ENNReal.ofReal (downP i) *
          ∫⁻ ω, ENNReal.ofReal (u ^ (-(chainFrom (i - 1) ω t : ℤ))) ∂driveLaw := by
      intro t
      rw [← lintegral_step i (fun j ω => ENNReal.ofReal (u ^ (-(chainFrom j ω t : ℤ))))
        fun j => (measurable_term u j t).ennreal_ofReal]
      simp only [chainFrom_succ]
    have h2 : ∫⁻ ω, ENNReal.ofReal (u ^ (-(chainFrom i ω 0 : ℤ))) ∂driveLaw =
        ENNReal.ofReal (u ^ (-(i : ℤ))) := by simp [chainFrom]
    simp only [h1, h2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, green_step hu i]
    have g0 : ∀ j : ℕ, 0 ≤ green u (j + 1) / ((j : ℝ) + 1) := fun j =>
      div_nonneg (green_nonneg hu _) (by positivity)
    rw [ENNReal.ofReal_add (term_nonneg hu i)
      (add_nonneg (mul_nonneg (upP_nonneg i) (g0 _)) (mul_nonneg (downP_nonneg i) (g0 _))),
      ENNReal.ofReal_add (mul_nonneg (upP_nonneg i) (g0 _)) (mul_nonneg (downP_nonneg i) (g0 _)),
      ENNReal.ofReal_mul (upP_nonneg i), ENNReal.ofReal_mul (downP_nonneg i), add_comm]
    gcongr
    · exact ih (i + 1)
    · exact ih (i - 1)

theorem ae_sumE_ne_top (i : ℕ) : ∀ᵐ ω ∂driveLaw, sumE u i ω ≠ ∞ := by
  have h := (lintegral_sumE_le hu i).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (measurable_sumE u i) h.ne] with ω hω using hω.ne

theorem integrable_pathSumFrom (i : ℕ) : Integrable (pathSumFrom u i) driveLaw := by
  rw [show pathSumFrom u i = fun ω => (sumE u i ω).toReal from funext (pathSumFrom_eq hu i)]
  exact integrable_toReal_of_lintegral_ne_top (measurable_sumE u i).aemeasurable
    ((lintegral_sumE_le hu i).trans_lt ENNReal.ofReal_lt_top).ne

theorem integral_pathSumFrom_eq (i : ℕ) :
    ∫ ω, pathSumFrom u i ω ∂driveLaw = (∫⁻ ω, sumE u i ω ∂driveLaw).toReal := by
  simp only [pathSumFrom_eq hu]
  exact integral_toReal (measurable_sumE u i).aemeasurable
    ((ae_sumE_ne_top hu i).mono fun ω h => lt_top_iff_ne_top.2 h)

omit hu in
/-- Two solutions of the same one-step equation are proportional: `x i * y 0 = y i * x 0`. -/
theorem step_solution_unique {E x y : ℕ → ℝ}
    (hx : ∀ i, x i * E i = upP i * x (i + 1) + downP i * x (i - 1))
    (hy : ∀ i, y i * E i = upP i * y (i + 1) + downP i * y (i - 1)) (i : ℕ) :
    x i * y 0 = y i * x 0 := by
  have hup : ∀ i, upP i ≠ 0 := fun i => by unfold upP; positivity
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · ring
    · have h1 := ih i (by omega)
      have h2 : downP i * x (i - 1) * y 0 = downP i * y (i - 1) * x 0 := by
        have := ih (i - 1) (by omega)
        linear_combination downP i * this
      refine mul_left_cancel₀ (hup i) ?_
      linear_combination E i * h1 - h2 - y 0 * hx i + x 0 * hy i

/-- The expected sum from the start `i`. -/
theorem integral_pathSumFrom (i : ℕ) :
    ∫ ω, pathSumFrom u i ω ∂driveLaw = green u (i + 1) / (i + 1) := by
  set e : ℕ → ℝ := fun i => ∫ ω, pathSumFrom u i ω ∂driveLaw with he
  set D : ℕ → ℝ := fun i => green u (i + 1) / (i + 1) - e i with hD
  have hfin : ∀ i, ∫⁻ ω, sumE u i ω ∂driveLaw ≠ ∞ := fun i =>
    ((lintegral_sumE_le hu i).trans_lt ENNReal.ofReal_lt_top).ne
  have he1 : ∀ i, e i = u ^ (-(i : ℤ)) + (upP i * e (i + 1) + downP i * e (i - 1)) := by
    intro i
    have h1 : ∫⁻ ω, sumE u i ω ∂driveLaw = ENNReal.ofReal (u ^ (-(i : ℤ))) +
        (ENNReal.ofReal (upP i) * ∫⁻ ω, sumE u (i + 1) ω ∂driveLaw +
          ENNReal.ofReal (downP i) * ∫⁻ ω, sumE u (i - 1) ω ∂driveLaw) := by
      rw [← lintegral_step i (sumE u) (measurable_sumE u)]
      simp only [fun ω => sumE_step u i ω]
      rw [lintegral_add_left measurable_const]
      simp
    simp only [he, integral_pathSumFrom_eq hu]
    rw [h1, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)⟩),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (term_nonneg hu i),
      ENNReal.toReal_ofReal (upP_nonneg i), ENNReal.toReal_ofReal (downP_nonneg i)]
  have hD1 : ∀ i, D i * 1 = upP i * D (i + 1) + downP i * D (i - 1) := by
    intro i
    simp only [hD]
    rw [he1 i, green_step hu i]
    ring
  have hD2 : ∀ i, D i = D 0 := by
    intro i
    have := step_solution_unique (E := fun _ => 1) (y := fun _ => 1) hD1
      (fun i => by have := upP_add_downP i; linarith) i
    simpa using this
  have hD3 : ∀ i, 0 ≤ D i := by
    intro i
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_sumE_le hu i)
    rw [ENNReal.toReal_ofReal (div_nonneg (green_nonneg hu _) (by positivity)),
      ← integral_pathSumFrom_eq hu] at h1
    simp only [hD, he]; linarith
  have he0 : ∀ i, 0 ≤ e i := fun i => by
    simp only [he, integral_pathSumFrom_eq hu]; exact ENNReal.toReal_nonneg
  have hD4 : D 0 ≤ 0 := by
    have hlim : Tendsto (fun i : ℕ => 2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine ge_of_tendsto' hlim fun i => ?_
    rw [← hD2 i]
    have h1 := green_le hu (i + 1)
    have h2 : green u (i + 1) / ((i : ℝ) + 1) ≤
        2 * (1 + u⁻¹) / (1 - u⁻¹) ^ 3 / ((i : ℝ) + 1) := by gcongr
    have := he0 i
    simp only [hD]; linarith
  have h0 : D i = 0 := by rw [hD2 i]; exact le_antisymm hD4 (hD3 0)
  simp only [hD] at h0
  linarith

/-! ### No atoms -/

omit hu in
/-- The event that the series from the start `i` converges to `x`. -/
def sumEvent (u : ℝ) (i : ℕ) (x : ℝ) : Set (ℕ → unitInterval) :=
  {ω | HasSum (fun t : ℕ => u ^ (-(chainFrom i ω t : ℤ))) x}

theorem measurableSet_sumEvent (i : ℕ) (x : ℝ) : MeasurableSet (sumEvent u i x) := by
  have e : sumEvent u i x = {ω | sumE u i ω ≠ ∞} ∩ {ω | pathSumFrom u i ω = x} := by
    ext ω
    constructor
    · intro h
      refine ⟨?_, h.tsum_eq⟩
      have := ENNReal.ofReal_tsum_of_nonneg (fun t => term_nonneg hu (chainFrom i ω t)) h.summable
      change sumE u i ω ≠ ∞
      unfold sumE
      rw [← this]
      exact ENNReal.ofReal_ne_top
    · rintro ⟨h1, h2⟩
      have := (summable_of_ne_top hu h1).hasSum
      change HasSum _ x
      rw [← h2]
      exact this
  rw [e]
  exact ((measurable_sumE u i) (measurableSet_singleton _).compl).inter
    ((measurable_pathSumFrom hu i) (measurableSet_singleton _))

omit hu in
theorem sumEvent_step (u : ℝ) (i : ℕ) (x : ℝ) :
    sumEvent u i x = {ω | shift ω ∈ sumEvent u (move i (ω 0)) (x - u ^ (-(i : ℤ)))} := by
  ext ω
  change HasSum _ x ↔ HasSum _ _
  rw [← hasSum_nat_add_iff' 1]
  simp only [chainFrom_succ, Finset.sum_range_one]
  rfl

omit hu in
/-- The probability that the series from the start `i` converges to `x`. -/
noncomputable def atom (u : ℝ) (i : ℕ) (x : ℝ) : ℝ := (driveLaw (sumEvent u i x)).toReal

omit hu in
theorem atom_nonneg (u : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ atom u i x := ENNReal.toReal_nonneg

omit hu in
theorem atom_le_one (u : ℝ) (i : ℕ) (x : ℝ) : atom u i x ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := driveLaw) (s := sumEvent u i x))
  simpa [atom] using this

theorem atom_step (i : ℕ) (x : ℝ) : atom u i x =
    upP i * atom u (i + 1) (x - u ^ (-(i : ℤ))) + downP i * atom u (i - 1) (x - u ^ (-(i : ℤ))) := by
  unfold atom
  rw [sumEvent_step, measure_step i (fun j => sumEvent u j (x - u ^ (-(i : ℤ))))
    (fun j => measurableSet_sumEvent hu j _),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (upP_nonneg i),
    ENNReal.toReal_ofReal (downP_nonneg i)]

/-- For distinct values the probabilities add up to at most `1`. -/
theorem sum_atom_le_one (i n : ℕ) (y : ℕ → ℝ) (hy : Function.Injective y) :
    ∑ l ∈ Finset.range n, atom u i (y l) ≤ 1 := by
  unfold atom
  rw [← ENNReal.toReal_sum fun l _ => measure_ne_top _ _, ← measure_biUnion_finset]
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans (by simp)
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab (hy ?_)
    exact HasSum.unique h1 h2
  · exact fun l _ => measurableSet_sumEvent hu i _

theorem atom_eq_zero (i : ℕ) (x : ℝ) : atom u i x = 0 := by
  have hu0 : 0 < u := by linarith
  set A : Set ℝ := Set.range fun p : ℕ × ℝ => atom u p.1 p.2 with hA
  have hbdd : BddAbove A := ⟨1, by rintro _ ⟨p, rfl⟩; exact atom_le_one u _ _⟩
  set s := sSup A with hs
  have hle : ∀ i x, atom u i x ≤ s := fun i x => le_csSup hbdd ⟨(i, x), rfl⟩
  have hs0 : 0 ≤ s := (atom_nonneg u 0 0).trans (hle 0 0)
  by_contra hne
  have hspos : 0 < s := lt_of_lt_of_le (lt_of_le_of_ne (atom_nonneg u i x) (Ne.symm hne)) (hle i x)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 / s ≤ n := exists_nat_ge _
  have hn' : 2 ≤ ((n : ℝ) + 1) * s := by
    rw [div_le_iff₀ hspos] at hn; nlinarith
  -- the bound at every state `i + 1`
  have key : ∀ i x, atom u (i + 1) x ≤ s - (1 / 4) ^ n := by
    intro i x
    set cp := u ^ (-((i + 1 : ℕ) : ℤ)) + u ^ (-((i + 2 : ℕ) : ℤ)) with hcp
    set cm := u ^ (-((i + 1 : ℕ) : ℤ)) + u ^ (-(i : ℤ)) with hcm
    have hc : cp ≠ cm := by
      intro h
      have h1 : u ^ (-((i + 2 : ℕ) : ℤ)) < u ^ (-(i : ℤ)) :=
        zpow_lt_zpow_right₀ hu (by push_cast; omega)
      linarith
    have two : ∀ x, atom u (i + 1) x ≤
        1 / 4 * atom u (i + 1) (x - cp) + 1 / 4 * atom u (i + 1) (x - cm) + 1 / 2 * s := by
      intro x
      have h1 := atom_step hu (i + 1) x
      have h2 := atom_step hu (i + 2) (x - u ^ (-((i + 1 : ℕ) : ℤ)))
      have h3 := atom_step hu i (x - u ^ (-((i + 1 : ℕ) : ℤ)))
      rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by ring] at h1
      rw [show i + 2 - 1 = i + 1 by omega, sub_sub, ← hcp] at h2
      rw [sub_sub, ← hcm] at h3
      have p1 : upP (i + 1) * downP (i + 2) = 1 / 4 := by
        unfold upP downP; push_cast; field_simp; ring
      have p2 : downP (i + 1) * upP i = 1 / 4 := by
        unfold upP downP; push_cast; field_simp; ring
      have p3 : upP (i + 1) * upP (i + 2) + downP (i + 1) * downP i = 1 / 2 := by
        have e1 := upP_add_downP (i + 1)
        have e2 := upP_add_downP (i + 2)
        have e3 := upP_add_downP i
        linear_combination e1 + upP (i + 1) * e2 + downP (i + 1) * e3 - p1 - p2
      have q1 : upP (i + 1) * upP (i + 2) * atom u (i + 2 + 1) (x - cp) ≤
          upP (i + 1) * upP (i + 2) * s :=
        mul_le_mul_of_nonneg_left (hle _ _) (mul_nonneg (upP_nonneg _) (upP_nonneg _))
      have q2 : downP (i + 1) * downP i * atom u (i - 1) (x - cm) ≤
          downP (i + 1) * downP i * s :=
        mul_le_mul_of_nonneg_left (hle _ _) (mul_nonneg (downP_nonneg _) (downP_nonneg _))
      have e : atom u (i + 1) x = 1 / 4 * atom u (i + 1) (x - cp) + 1 / 4 * atom u (i + 1) (x - cm) +
          (upP (i + 1) * upP (i + 2) * atom u (i + 2 + 1) (x - cp) +
            downP (i + 1) * downP i * atom u (i - 1) (x - cm)) := by
        linear_combination h1 + upP (i + 1) * h2 + downP (i + 1) * h3 +
          atom u (i + 1) (x - cp) * p1 + atom u (i + 1) (x - cm) * p2
      have e4 : (upP (i + 1) * upP (i + 2) + downP (i + 1) * downP i) * s = 1 / 2 * s := by rw [p3]
      linarith
    have minus : ∀ (n : ℕ) (x : ℝ), atom u (i + 1) x ≤
        (1 / 4) ^ n * atom u (i + 1) (x - n * cm) + (1 - (1 / 4) ^ n) * s := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have h1 := two x
        have h2 := ih (x - cm)
        have h3 := hle (i + 1) (x - cp)
        rw [show x - cm - n * cm = x - ((n + 1 : ℕ) : ℝ) * cm by push_cast; ring] at h2
        rw [pow_succ]
        nlinarith
    have many : ∀ (n : ℕ) (x : ℝ), atom u (i + 1) x ≤
        (1 / 4) ^ n * ∑ l ∈ Finset.range (n + 1), atom u (i + 1) (x - (l * cp + ((n : ℝ) - l) * cm)) +
          (1 - (n + 1) * (1 / 4) ^ n) * s := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have h1 := two x
        have h2 := ih (x - cp)
        have h3 := minus n (x - cm)
        rw [Finset.sum_range_succ']
        have e1 : ∀ l ∈ Finset.range (n + 1),
            atom u (i + 1) (x - cp - (l * cp + ((n : ℝ) - l) * cm)) =
              atom u (i + 1) (x - (((l + 1 : ℕ) : ℝ) * cp + (((n + 1 : ℕ) : ℝ) - (l + 1 : ℕ)) * cm)) := by
          intro l _; congr 1; push_cast; ring
        rw [Finset.sum_congr rfl e1] at h2
        have e2 : x - cm - n * cm = x - (((0 : ℕ) : ℝ) * cp + (((n + 1 : ℕ) : ℝ) - (0 : ℕ)) * cm) := by
          push_cast; ring
        rw [e2] at h3
        rw [pow_succ]
        push_cast at h2 h3 ⊢
        nlinarith
    have h1 := many n x
    have h2 := sum_atom_le_one hu (i + 1) (n + 1)
      (fun l => x - (l * cp + ((n : ℝ) - l) * cm)) (by
        intro a b hab
        simp only at hab
        have h3 : ((a : ℝ) - b) * (cp - cm) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact_mod_cast sub_eq_zero.1 h
        · exact absurd (sub_eq_zero.1 h) hc)
    have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h4.le
    nlinarith
  have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have hsup : s ≤ s - (1 / 4) ^ n := by
    refine csSup_le ⟨_, ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨⟨i, x⟩, rfl⟩
    rcases i with _ | i
    · have h1 := atom_step hu 0 x
      have h2 : upP 0 = 1 := by norm_num [upP]
      have h3 : downP 0 = 0 := by norm_num [downP]
      rw [h2, h3, one_mul, zero_mul, add_zero] at h1
      simp only
      rw [h1]
      exact key 0 _
    · exact key i x
  linarith

/-! ### The variable `Z` -/

theorem ae_summable (i : ℕ) :
    ∀ᵐ ω ∂driveLaw, Summable fun t : ℕ => u ^ (-(chainFrom i ω t : ℤ)) :=
  (ae_sumE_ne_top hu i).mono fun _ h => summable_of_ne_top hu h

theorem measure_pathSumFrom_eq (i : ℕ) (x : ℝ) : driveLaw {ω | pathSumFrom u i ω = x} = 0 := by
  have h1 : driveLaw (sumEvent u i x) = 0 := by
    have h := atom_eq_zero hu i x
    exact ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (measure_ne_top _ _)
  refine measure_mono_null (t := sumEvent u i x ∪
    {ω | ¬ Summable fun t : ℕ => u ^ (-(chainFrom i ω t : ℤ))}) (fun ω hω => ?_)
    (measure_union_null h1 (ae_iff.1 (ae_summable hu i)))
  by_cases hs : Summable fun t : ℕ => u ^ (-(chainFrom i ω t : ℤ))
  · left
    have := hs.hasSum
    change HasSum _ x
    rw [← show pathSumFrom u i ω = x from hω]
    exact this
  · right; exact hs

theorem measurable_limitVar : Measurable (limitVar u) := by
  have h : Measurable (pathSum u) := by
    rw [show pathSum u = pathSumFrom u 0 from funext (pathSum_eq u)]
    exact measurable_pathSumFrom hu 0
  exact (h.comp measurable_fst).add (measurable_const.mul (h.comp measurable_snd))

theorem ae_fst {p : (ℕ → unitInterval) → Prop} (h : ∀ᵐ ω ∂driveLaw, p ω) :
    ∀ᵐ q ∂pairLaw, p q.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem ae_snd {p : (ℕ → unitInterval) → Prop} (h : ∀ᵐ ω ∂driveLaw, p ω) :
    ∀ᵐ q ∂pairLaw, p q.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

theorem one_le_pathSumFrom_zero {ω : ℕ → unitInterval}
    (h : Summable fun t : ℕ => u ^ (-(chainFrom 0 ω t : ℤ))) : 1 ≤ pathSumFrom u 0 ω := by
  have := h.le_tsum 0 (fun t _ => term_nonneg hu _)
  simpa [chainFrom, pathSumFrom] using this

/-- For `u > 1`, almost surely both series in `Z` converge and `Z > 1`. Moreover `Z` is integrable
with `E Z = 2u(u+1)/(u-1)²`, and `P(Z = x) = 0` for every real `x`. -/
theorem limitVar_facts_aux : (∀ᵐ p ∂pairLaw, Summable (fun t : ℕ => u ^ (-(chain p.1 t : ℤ))) ∧
        Summable (fun t : ℕ => u ^ (-(chain p.2 t : ℤ))) ∧ 1 < limitVar u p) ∧
      Integrable (limitVar u) pairLaw ∧
      ∫ p, limitVar u p ∂pairLaw = 2 * u * (u + 1) / (u - 1) ^ 2 ∧
      ∀ x : ℝ, pairLaw {p | limitVar u p = x} = 0 := by
  have hu0 : 0 < u := by linarith
  have hi : 0 < u⁻¹ := by positivity
  have hint := integrable_pathSumFrom hu 0
  have hi1 : Integrable (fun p : (ℕ → unitInterval) × (ℕ → unitInterval) =>
      pathSumFrom u 0 p.1) pairLaw := hint.comp_fst driveLaw
  have hi2 : Integrable (fun p : (ℕ → unitInterval) × (ℕ → unitInterval) =>
      pathSumFrom u 0 p.2) pairLaw := hint.comp_snd driveLaw
  have eZ : limitVar u = fun p => pathSumFrom u 0 p.1 + u⁻¹ * pathSumFrom u 0 p.2 := by
    funext p; simp only [limitVar, pathSum_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_fst hu (ae_summable hu 0), ae_snd hu (ae_summable hu 0)] with p h1 h2
    simp only [chain_eq_chainFrom, eZ]
    refine ⟨h1, h2, ?_⟩
    have h3 := one_le_pathSumFrom_zero hu h1
    have h4 := one_le_pathSumFrom_zero hu h2
    have : u⁻¹ * 1 ≤ u⁻¹ * pathSumFrom u 0 p.2 := by gcongr
    linarith
  · rw [eZ]; exact hi1.add (hi2.const_mul _)
  · rw [eZ, integral_add hi1 (hi2.const_mul _), integral_const_mul]
    have e1 : ∫ p, pathSumFrom u 0 p.1 ∂pairLaw = ∫ ω, pathSumFrom u 0 ω ∂driveLaw := by
      unfold pairLaw; rw [integral_fun_fst]; simp
    have e2 : ∫ p, pathSumFrom u 0 p.2 ∂pairLaw = ∫ ω, pathSumFrom u 0 ω ∂driveLaw := by
      unfold pairLaw; rw [integral_fun_snd]; simp
    rw [e1, e2, integral_pathSumFrom hu 0]
    have h1 : u - 1 ≠ 0 := by linarith
    have h2 : (1 : ℝ) - u⁻¹ ≠ 0 := by
      have := (inv_mem hu).2; linarith
    unfold green
    push_cast
    field_simp
    ring
  · intro x
    have hm : MeasurableSet {p | limitVar u p = x} :=
      (measurable_limitVar hu) (measurableSet_singleton x)
    unfold pairLaw
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun ω => ?_
    have : Prod.mk ω ⁻¹' {p | limitVar u p = x} ⊆
        {ω' | pathSumFrom u 0 ω' = u * (x - pathSumFrom u 0 ω)} := by
      intro ω' h
      have h : limitVar u (ω, ω') = x := h
      rw [eZ] at h
      change pathSumFrom u 0 ω' = _
      rw [← h]
      field_simp
      ring
    exact measure_mono_null this (measure_pathSumFrom_eq hu 0 _)

end

/-- For `u > 1`, almost surely both series in `Z` converge and `Z > 1`. Moreover `Z` is integrable
with `E Z = 2u(u+1)/(u-1)²`, and `P(Z = x) = 0` for every real `x`. -/
theorem limitVar_facts (u : ℝ) (hu : 1 < u) :
    (∀ᵐ p ∂pairLaw, Summable (fun t : ℕ => u ^ (-(chain p.1 t : ℤ))) ∧
        Summable (fun t : ℕ => u ^ (-(chain p.2 t : ℤ))) ∧ 1 < limitVar u p) ∧
      Integrable (limitVar u) pairLaw ∧
      ∫ p, limitVar u p ∂pairLaw = 2 * u * (u + 1) / (u - 1) ^ 2 ∧
      ∀ x : ℝ, pairLaw {p | limitVar u p = x} = 0 :=
  limitVar_facts_aux hu

end LumpSumPeriodicCorrectionNeverConstant
