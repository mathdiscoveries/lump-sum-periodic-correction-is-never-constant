/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import LumpSumPeriodicCorrectionNeverConstant.Harmonics

/-!
# Fourier coefficients of real-analytic periodic functions

Compactness gives a bound `C n! R^n` for the `n`-th derivative of a real-analytic `1`-periodic
function. After `n` integrations by parts with `n` proportional to `m`, its Fourier coefficients
decay exponentially.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open Filter Topology Set MeasureTheory
open scoped Real

/-- Near a point of analyticity the derivatives grow at most like `C n! R^n`. -/
theorem local_deriv_bound {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ t ∈ 𝓝 x₀, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x ∈ t, ∀ n : ℕ,
      |iteratedDeriv n f x| ≤ C * n.factorial * R ^ n := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  obtain ⟨C, hC, hpC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  -- the complex power series
  set a : ℕ → ℝ := fun n => p n fun _ => 1 with ha
  have haC : ∀ n, |a n| * (ρ : ℝ) ^ n ≤ C := fun n => by
    refine le_trans ?_ (hpC n)
    gcongr
    have h := (p n).le_opNorm fun _ => (1 : ℝ)
    simp only [norm_one, Finset.prod_const_one, mul_one] at h
    exact h
  set F : ℂ → ℂ := fun z => ∑' n, (a n : ℂ) * z ^ n with hF
  have hterm : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) (ρ / 2),
      ‖(a n : ℂ) * z ^ n‖ ≤ C * (1 / 2) ^ n := by
    intro n z hz
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |a n| * ‖z‖ ^ n ≤ |a n| * (ρ / 2) ^ n := by gcongr
      _ = |a n| * (ρ : ℝ) ^ n * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ _ := by gcongr; exact haC n
  have hSum : Summable fun n : ℕ => C * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 (ρ / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm hSum
      (fun n => ((differentiable_id.pow n).const_mul _).differentiableOn) Metric.isOpen_ball hterm
  have hFb : ∀ z ∈ Metric.ball (0 : ℂ) (ρ / 2), ‖F z‖ ≤ 2 * C := by
    intro z hz
    refine (tsum_of_norm_bounded hSum.hasSum fun n => hterm n z hz).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hreal : ∀ h : ℝ, |h| < ρ / 2 → f (x₀ + h) = (F h).re := by
    intro h hh
    have h1 : h ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_trans ?_ hρr
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 (by rw [Real.norm_eq_abs]; linarith)
    have h2 := (hp.hasSum h1).tsum_eq
    have h3 : F h = ((∑' n, a n * h ^ n : ℝ) : ℂ) := by
      rw [hF, Complex.ofReal_tsum]; exact tsum_congr fun n => by push_cast; rfl
    rw [h3, Complex.ofReal_re, ← h2]
    refine tsum_congr fun n => ?_
    have := (p n).map_smul_univ (fun _ => h) (fun _ => 1)
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [this, mul_comm]
  -- the derivatives agree on the real axis
  have hmem : ∀ h : ℝ, |h| < ρ / 2 → (h : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := fun h hh => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact hh
  have hopen : ∀ h : ℝ, |h| < ρ / 2 → ∀ᶠ y : ℝ in 𝓝 h, |y| < (ρ : ℝ) / 2 := fun h hh =>
    (continuous_abs.tendsto h).eventually_lt_const hh
  have hanal : AnalyticOnNhd ℂ F (Metric.ball 0 (ρ / 2)) :=
    hFd.analyticOnNhd Metric.isOpen_ball
  have hder : ∀ n : ℕ, ∀ h : ℝ, |h| < ρ / 2 →
      iteratedDeriv n f (x₀ + h) = (iteratedDeriv n F h).re := by
    intro n
    induction n with
    | zero => intro h hh; simpa using hreal h hh
    | succ n ih =>
      intro h hh
      have h1 : DifferentiableAt ℂ (iteratedDeriv n F) h :=
        (by rw [iteratedDeriv_eq_iterate]; exact (hanal.iterated_deriv n) _ (hmem h hh) :
          AnalyticAt ℂ (iteratedDeriv n F) h).differentiableAt
      have h2 := h1.hasDerivAt.real_of_complex
      have h3 : HasDerivAt (fun y : ℝ => iteratedDeriv n f (x₀ + y))
          (deriv (iteratedDeriv n F) h).re h :=
        h2.congr_of_eventuallyEq ((hopen h hh).mono fun y hy => ih y hy)
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ← h3.deriv, deriv_comp_const_add]
  -- the estimate of Cauchy
  refine ⟨Metric.ball x₀ (ρ / 4), Metric.ball_mem_nhds _ (by positivity), 2 * C, 8 / ρ,
    by positivity, by positivity, fun x hx n => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h1 := hder n (x - x₀) (by linarith)
  rw [add_sub_cancel] at h1
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hsub : Metric.closedBall ((x - x₀ : ℝ) : ℂ) (ρ / 8) ⊆ Metric.ball 0 (ρ / 2) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have h2 := norm_add_le (z - ((x - x₀ : ℝ) : ℂ)) ((x - x₀ : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show (0 : ℝ) < ρ / 8 by positivity) (c := ((x - x₀ : ℝ) : ℂ)) (f := F) (C := 2 * C)
    (hFd.diffContOnCl_ball hsub)
    (fun z hz => hFb z (hsub (Metric.sphere_subset_closedBall hz)))
  refine h2.trans (le_of_eq ?_)
  rw [div_pow, div_pow]
  field_simp

/-- For a real-analytic `1`-periodic function the derivatives grow uniformly at most like
`C n! R^n`. -/
theorem uniform_deriv_bound {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hp : Function.Periodic f 1) : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (x : ℝ) (n : ℕ),
      |iteratedDeriv n f x| ≤ C * n.factorial * R ^ n := by
  have h : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ n : ℕ,
      |iteratedDeriv n f x| ≤ C * n.factorial * R ^ n := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x ∈ s, ∀ n : ℕ,
      |iteratedDeriv n f x| ≤ C * n.factorial * R ^ n) ?_ ?_ ?_ ?_
    · exact ⟨0, 0, le_rfl, le_rfl, fun x hx => absurd hx (notMem_empty x)⟩
    · rintro s t hst ⟨C, R, hC, hR, h⟩
      exact ⟨C, R, hC, hR, fun x hx => h x (hst hx)⟩
    · rintro s t ⟨C, R, hC, hR, h⟩ ⟨C', R', hC', hR', h'⟩
      refine ⟨max C C', max R R', le_max_of_le_left hC, le_max_of_le_left hR, ?_⟩
      rintro x (hx | hx) n
      · refine (h x hx n).trans ?_
        have := le_max_left C C'; have := le_max_left R R'
        have := hC.trans (le_max_left C C')
        gcongr
      · refine (h' x hx n).trans ?_
        have := le_max_right C C'; have := le_max_right R R'
        have := hC.trans (le_max_left C C')
        gcongr
    · intro x _
      obtain ⟨t, ht, h⟩ := local_deriv_bound (hf x trivial)
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨C, R, hC, hR, h⟩ := h
  refine ⟨C, R + 1, hC, by linarith, fun x n => ?_⟩
  have hpn : Function.Periodic (iteratedDeriv n f) 1 := fun y => by
    have := iteratedDeriv_comp_add_const n f 1
    rw [show (fun z => f (z + 1)) = f from funext hp] at this
    exact (congrFun this y).symm
  obtain ⟨y, hy, hxy⟩ := hpn.exists_mem_Ico₀ one_pos x
  rw [hxy]
  refine (h y ⟨hy.1, hy.2.le⟩ n).trans ?_
  gcongr
  linarith

/-- `n` integrations by parts. -/
theorem integral_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hp : Function.Periodic f 1) (m : ℤ) (n : ℕ) :
    ∫ s in (0 : ℝ)..1, ((iteratedDeriv n f s : ℝ) : ℂ) * chr m s =
      (2 * π * Complex.I * m) ^ n * ∫ s in (0 : ℝ)..1, (f s : ℂ) * chr m s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : ∀ k, AnalyticOnNhd ℝ (iteratedDeriv k f) Set.univ := fun k => by
      rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv k
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((iteratedDeriv n f s : ℝ) : ℂ))
        ((iteratedDeriv (n + 1) f s : ℝ) : ℂ) s := fun s => by
      rw [iteratedDeriv_succ]
      exact ((hA n s trivial).differentiableAt.hasDerivAt).ofReal_comp
    have hc : ∀ k, Continuous fun s : ℝ => ((iteratedDeriv k f s : ℝ) : ℂ) := fun k =>
      Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun s =>
        (hA k s trivial).continuousAt)
    have hch := continuous_chr m
    have h := intervalIntegral.integral_deriv_mul_eq_sub
      (a := 0) (b := 1) (u := fun s : ℝ => ((iteratedDeriv n f s : ℝ) : ℂ)) (v := chr m)
      (fun s _ => hd s) (fun s _ => hasDerivAt_chr m s)
      ((hc (n + 1)).intervalIntegrable _ _)
      ((hch.mul continuous_const).intervalIntegrable _ _)
    have hpn : iteratedDeriv n f 1 = iteratedDeriv n f 0 := by
      have := iteratedDeriv_comp_add_const n f 1
      rw [show (fun z => f (z + 1)) = f from funext hp] at this
      have := congrFun this 0
      simpa using this.symm
    have hc1 : chr m 1 = chr m 0 := by have := chr_periodic m 0; rwa [zero_add] at this
    have e : ∀ s : ℝ, ((iteratedDeriv n f s : ℝ) : ℂ) * (chr m s * -(2 * π * Complex.I * m)) =
        -(2 * π * Complex.I * m) * (((iteratedDeriv n f s : ℝ) : ℂ) * chr m s) := fun s => by ring
    have h1 : IntervalIntegrable (fun s : ℝ => ((iteratedDeriv (n + 1) f s : ℝ) : ℂ) * chr m s)
        volume 0 1 := ((hc (n + 1)).mul hch).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s : ℝ => -(2 * π * Complex.I * m) *
        (((iteratedDeriv n f s : ℝ) : ℂ) * chr m s)) volume 0 1 :=
      (((hc n).mul hch).intervalIntegrable _ _).const_mul _
    simp only [e] at h
    rw [hpn, hc1, sub_self, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, ih] at h
    rw [pow_succ]
    linear_combination h

/-- The Fourier coefficients of a real-analytic `1`-periodic function decay exponentially. -/
theorem analytic_decay {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hp : Function.Periodic f 1) : ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ m : ℕ, 1 ≤ m →
      ‖∫ s in (0 : ℝ)..1, (f s : ℂ) * chr m s‖ ≤ C * q ^ m := by
  obtain ⟨C, R, hC, hR, h⟩ := uniform_deriv_bound hf hp
  have hπ := Real.pi_pos
  set b := 2 * π / R / Real.exp 1 with hb
  have hb0 : 0 < b := by positivity
  refine ⟨C * Real.exp 1, Real.exp (-b), (Real.exp_pos _).le, Real.exp_lt_one_iff.2 (by linarith),
    fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set I := ∫ s in (0 : ℝ)..1, (f s : ℂ) * chr m s with hI
  set n := ⌊b * m⌋₊ with hn
  have hn1 : (n : ℝ) ≤ b * m := Nat.floor_le (by positivity)
  have hn2 : b * m < n + 1 := Nat.lt_floor_add_one _
  have hc : 0 < 2 * π * m := by positivity
  -- the bound after `n` integrations by parts
  have h1 : (2 * π * m) ^ n * ‖I‖ ≤ C * n.factorial * R ^ n := by
    have h2 := integral_iteratedDeriv hf hp m n
    have h3 : ‖∫ s in (0 : ℝ)..1, ((iteratedDeriv n f s : ℝ) : ℂ) * chr m s‖ ≤
        C * n.factorial * R ^ n := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_).trans
        (le_of_eq (by rw [sub_zero, abs_one, mul_one]))
      rw [norm_mul, norm_chr, mul_one, Complex.norm_real]
      exact h s n
    rw [h2, norm_mul, norm_pow] at h3
    have h4 : ‖(2 * π * Complex.I * ((m : ℤ) : ℂ) : ℂ)‖ = 2 * π * m := by
      simp [abs_of_pos hπ]
    rwa [h4] at h3
  have h5 : (n.factorial : ℝ) * R ^ n ≤ (2 * π * m) ^ n * Real.exp (-n) := by
    have h6 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc (n.factorial : ℝ) * R ^ n ≤ (n : ℝ) ^ n * R ^ n := by gcongr
      _ = (n * R) ^ n := by rw [mul_pow]
      _ ≤ (2 * π * m * Real.exp (-1)) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          calc (n : ℝ) * R ≤ b * m * R := by gcongr
            _ = 2 * π * m * Real.exp (-1) := by rw [hb, Real.exp_neg]; field_simp
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h7 : ‖I‖ ≤ C * Real.exp (-n) := by
    have h8 : 0 < (2 * π * m) ^ n := pow_pos hc n
    refine le_of_mul_le_mul_left (h1.trans ?_) h8
    calc C * n.factorial * R ^ n = C * (n.factorial * R ^ n) := by ring
      _ ≤ C * ((2 * π * m) ^ n * Real.exp (-n)) := by gcongr
      _ = _ := by ring
  refine h7.trans ?_
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  gcongr
  linarith

end LumpSumPeriodicCorrectionNeverConstant
