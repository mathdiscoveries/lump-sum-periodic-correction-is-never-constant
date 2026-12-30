/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Compare
public import LumpSumPeriodicCorrectionNeverConstant.Laplace

/-!
# From counting sign sequences to the killed walk

Averages over the `2^N` sign sequences are computed by conditioning on the first sign. The event that
the minimum of the walk is `-d` is the event that the walk started at `d+1` stays positive and the
walk started at `d` does not.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

theorem walk_zero {N : ℕ} (ω : Fin N → Bool) : walk ω 0 = 0 := by simp [walk]

theorem walk_cons {N : ℕ} (b : Bool) (ω : Fin N → Bool) (t : ℕ) :
    walk (Fin.cons b ω : Fin (N + 1) → Bool) (t + 1) = (if b then 1 else -1) + walk ω t := by
  unfold walk
  rw [Fin.sum_univ_succ]
  simp

/-- The average over all sign sequences of length `N`. -/
noncomputable def avg {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ := (∑ ω, f ω) / 2 ^ N

theorem avg_succ {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) :
    avg f = (avg (fun ω => f (Fin.cons true ω)) + avg fun ω => f (Fin.cons false ω)) / 2 := by
  unfold avg
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have e : ∀ (b : Bool) (y : Fin N → Bool),
      (Fin.consEquiv fun _ : Fin (N + 1) => Bool) (b, y) = Fin.cons b y := fun _ _ => rfl
  simp only [e]
  rw [pow_succ]
  field_simp

theorem avg_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg
  have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => h ω
  gcongr

theorem avg_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    avg (fun ω => f ω - g ω) = avg f - avg g := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem avg_const_add {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    avg (fun ω => c + f ω) = c + avg f := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]; simp

theorem avg_const_mul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    avg (fun ω => c * f ω) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_sum {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ) :
    avg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, avg (f i) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

/-- The walk started at `k` is positive at all dates `0, …, N`. -/
def Alive {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : Prop :=
  ∀ t ∈ Finset.range (N + 1), 0 < (k : ℤ) + walk ω t

instance {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : Decidable (Alive k ω) := by
  unfold Alive; infer_instance

/-- The position at date `t` of the walk started at `k`, cut off at `0`. -/
def pos {N : ℕ} (k : ℕ) (ω : Fin N → Bool) (t : ℕ) : ℕ := ((k : ℤ) + walk ω t).toNat

/-- The sum of `w` along the walk started at `k`. -/
noncomputable def addSum {N : ℕ} (w : ℕ → ℝ) (k : ℕ) (ω : Fin N → Bool) : ℝ :=
  ∑ t ∈ Finset.range (N + 1), w (pos k ω t)

theorem not_alive_zero {N : ℕ} (ω : Fin N → Bool) : ¬ Alive 0 ω := fun h => by
  have := h 0 (by simp); simp [walk_zero] at this

theorem Alive.succ {N : ℕ} {k : ℕ} {ω : Fin N → Bool} (h : Alive k ω) : Alive (k + 1) ω :=
  fun t ht => by have := h t ht; push_cast; omega

theorem alive_cons_true {N : ℕ} (k : ℕ) (ω : Fin N → Bool) :
    Alive (k + 1) (Fin.cons true ω : Fin (N + 1) → Bool) ↔ Alive (k + 2) ω := by
  constructor
  · intro h t ht
    have := h (t + 1) (by simp at ht ⊢; omega)
    rw [walk_cons] at this
    push_cast at this ⊢; simp at this; omega
  · intro h t ht
    rcases t with _ | t
    · rw [walk_zero]; push_cast; omega
    · have := h t (by simp at ht ⊢; omega)
      rw [walk_cons]; push_cast at this ⊢; simp; omega

theorem alive_cons_false {N : ℕ} (k : ℕ) (ω : Fin N → Bool) :
    Alive (k + 1) (Fin.cons false ω : Fin (N + 1) → Bool) ↔ Alive k ω := by
  constructor
  · intro h t ht
    have := h (t + 1) (by simp at ht ⊢; omega)
    rw [walk_cons] at this
    push_cast at this ⊢; simp at this; omega
  · intro h t ht
    rcases t with _ | t
    · rw [walk_zero]; push_cast; omega
    · have := h t (by simp at ht ⊢; omega)
      rw [walk_cons]; push_cast at this ⊢; simp; omega

theorem addSum_cons_true {N : ℕ} (w : ℕ → ℝ) (k : ℕ) (ω : Fin N → Bool) :
    addSum w (k + 1) (Fin.cons true ω : Fin (N + 1) → Bool) = w (k + 1) + addSum w (k + 2) ω := by
  unfold addSum
  rw [Finset.sum_range_succ' _ (N + 1), add_comm]
  congr 1
  · simp only [pos, walk_zero]; congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pos, walk_cons]; congr 2; push_cast; ring

theorem addSum_cons_false {N : ℕ} (w : ℕ → ℝ) (k : ℕ) (ω : Fin N → Bool) :
    addSum w (k + 1) (Fin.cons false ω : Fin (N + 1) → Bool) = w (k + 1) + addSum w k ω := by
  unfold addSum
  rw [Finset.sum_range_succ' _ (N + 1), add_comm]
  congr 1
  · simp only [pos, walk_zero]; congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pos, walk_cons]; congr 2; push_cast; simp

theorem alive_nil (k : ℕ) (ω : Fin 0 → Bool) : Alive k ω ↔ 0 < k := by
  simp [Alive, walk_zero]

theorem addSum_nil (w : ℕ → ℝ) (k : ℕ) (ω : Fin 0 → Bool) : addSum w k ω = w k := by
  simp [addSum, pos, walk_zero]

theorem avg_nil (f : (Fin 0 → Bool) → ℝ) : avg f = f default := by
  unfold avg
  rw [Fintype.sum_unique, pow_zero, div_one]
  exact congrArg f (Subsingleton.elim _ _)

/-- The indicator that the walk started at `k` is positive at all dates. -/
noncomputable def ind {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : ℝ := if Alive k ω then 1 else 0

theorem ind_zero {N : ℕ} (ω : Fin N → Bool) : ind 0 ω = 0 := by simp [ind, not_alive_zero]

theorem ind_cons_true {N : ℕ} (k : ℕ) (ω : Fin N → Bool) :
    ind (k + 1) (Fin.cons true ω : Fin (N + 1) → Bool) = ind (k + 2) ω := by
  simp only [ind, alive_cons_true]

theorem ind_cons_false {N : ℕ} (k : ℕ) (ω : Fin N → Bool) :
    ind (k + 1) (Fin.cons false ω : Fin (N + 1) → Bool) = ind k ω := by
  simp only [ind, alive_cons_false]

theorem ind_nil (k : ℕ) (ω : Fin 0 → Bool) : ind k ω = live k := by
  rcases k with _ | k <;> simp [ind, alive_nil, live]

theorem ind_nonneg {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : 0 ≤ ind k ω := by
  unfold ind; split_ifs <;> simp

theorem ind_le_succ {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : ind k ω ≤ ind (k + 1) ω := by
  unfold ind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.succ h2
  · simp
  · exact le_rfl

theorem avg_zero_fun {N : ℕ} : avg (fun _ : Fin N → Bool => (0 : ℝ)) = 0 := by simp [avg]

theorem damped_eq_avg (w : ℕ → ℝ) (N k : ℕ) : damped w N k =
    avg fun ω : Fin N → Bool => ind k ω * Real.exp (-addSum w k ω) := by
  induction N generalizing k with
  | zero => rw [avg_nil, ind_nil, addSum_nil, damped, mul_comm]
  | succ N ih =>
    rcases k with _ | k
    · simp [damped, dampStep, killStep, ind_zero, avg_zero_fun]
    · rw [avg_succ, damped, dampStep, killStep_succ, ih, ih, mul_div_assoc', mul_add,
        ← avg_const_mul, ← avg_const_mul]
      congr 3
      · funext ω
        rw [ind_cons_true, addSum_cons_true, neg_add, Real.exp_add]; ring
      · funext ω
        rw [ind_cons_false, addSum_cons_false, neg_add, Real.exp_add]; ring

theorem surv_eq_avg (N k : ℕ) : surv N k = avg fun ω : Fin N → Bool => ind k ω := by
  induction N generalizing k with
  | zero => rw [avg_nil, ind_nil]; rfl
  | succ N ih =>
    have e : surv (N + 1) k = killStep (surv N) k := by
      unfold surv; rw [Function.iterate_succ_apply']
    rw [e]
    rcases k with _ | k
    · simp [killStep, ind_zero, avg_zero_fun]
    · rw [avg_succ, killStep_succ, ih, ih]
      simp only [ind_cons_true, ind_cons_false]

theorem moment_eq_avg (v : ℕ → ℝ) (N k : ℕ) : moment v N k =
    avg fun ω : Fin N → Bool => ind k ω * addSum v k ω := by
  induction N generalizing k with
  | zero => rw [avg_nil, ind_nil, addSum_nil, moment, mul_comm]
  | succ N ih =>
    have e : surv (N + 1) k = killStep (surv N) k := by
      unfold surv; rw [Function.iterate_succ_apply']
    rw [moment]
    beta_reduce
    rw [e]
    rcases k with _ | k
    · simp [killStep, ind_zero, avg_zero_fun]
    · rw [avg_succ, killStep_succ, killStep_succ, ih, ih, surv_eq_avg, surv_eq_avg]
      have h1 : ∀ ω : Fin N → Bool, ind (k + 1) (Fin.cons true ω : Fin (N + 1) → Bool) *
          addSum v (k + 1) (Fin.cons true ω : Fin (N + 1) → Bool) =
          v (k + 1) * ind (k + 2) ω - -(ind (k + 2) ω * addSum v (k + 2) ω) := fun ω => by
        rw [ind_cons_true, addSum_cons_true]; ring
      have h2 : ∀ ω : Fin N → Bool, ind (k + 1) (Fin.cons false ω : Fin (N + 1) → Bool) *
          addSum v (k + 1) (Fin.cons false ω : Fin (N + 1) → Bool) =
          v (k + 1) * ind k ω - -(ind k ω * addSum v k ω) := fun ω => by
        rw [ind_cons_false, addSum_cons_false]; ring
      simp only [h1, h2]
      rw [avg_sub, avg_sub, avg_const_mul, avg_const_mul]
      have h3 : ∀ f : (Fin N → Bool) → ℝ, avg (fun ω => -f ω) = -avg f := fun f => by
        have := avg_const_mul (-1) f; simpa using this
      rw [h3, h3]; ring

/-! ### The minimum -/

/-- The indicator that the minimum of the walk over the dates `0, …, N` is `-d`. -/
noncomputable def lowInd {N : ℕ} (d : ℕ) (ω : Fin N → Bool) : ℝ := ind (d + 1) ω - ind d ω

theorem lowInd_nonneg {N : ℕ} (d : ℕ) (ω : Fin N → Bool) : 0 ≤ lowInd d ω :=
  sub_nonneg.2 (ind_le_succ d ω)

theorem lowInd_le {N : ℕ} (d : ℕ) (ω : Fin N → Bool) : lowInd d ω ≤ ind (d + 1) ω :=
  sub_le_self _ (ind_nonneg d ω)

theorem sum_lowInd {N : ℕ} (K : ℕ) (ω : Fin N → Bool) :
    ∑ d ∈ Finset.range K, lowInd d ω = ind K ω := by
  unfold lowInd
  rw [Finset.sum_range_sub (fun d => ind d ω), ind_zero, sub_zero]

theorem avg_lowInd (N d : ℕ) : avg (fun ω : Fin N → Bool => lowInd d ω) = minProb N d := by
  unfold lowInd
  rw [avg_sub, ← surv_eq_avg, ← surv_eq_avg, surv_eq_sum, surv_eq_sum, Finset.sum_range_succ]
  ring

/-- The weight `r^{k-1}` of the state `k ≥ 1`, with `r = 1/u`. -/
noncomputable def unitWeight (u : ℝ) (k : ℕ) : ℝ := u⁻¹ ^ (k - 1)

theorem addSum_const_mul {N : ℕ} (x : ℝ) (w : ℕ → ℝ) (k : ℕ) (ω : Fin N → Bool) :
    addSum (fun i => x * w i) k ω = x * addSum w k ω := by
  unfold addSum; rw [Finset.mul_sum]

theorem addSum_unitWeight_succ {N : ℕ} (u : ℝ) {k : ℕ} {ω : Fin N → Bool} (h : Alive k ω) :
    addSum (unitWeight u) (k + 1) ω = u⁻¹ * addSum (unitWeight u) k ω := by
  unfold addSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 := h t ht
  have e : pos (k + 1) ω t = pos k ω t + 1 := by unfold pos; push_cast; omega
  have e2 : pos k ω t = (pos k ω t - 1) + 1 := by unfold pos; omega
  unfold unitWeight
  rw [e, Nat.add_sub_cancel]
  conv_lhs => rw [e2]
  rw [pow_succ']

/-- The Laplace transform of the normalized sum on the event that the minimum is `-d`. -/
theorem avg_lowInd_exp (u x : ℝ) (N d : ℕ) :
    avg (fun ω : Fin N → Bool => lowInd d ω * Real.exp (-(x * addSum (unitWeight u) (d + 1) ω))) =
      damped (lapWeight u x) N (d + 1) - damped (lapWeight u (x / u)) N d := by
  have e : ∀ y : ℝ, lapWeight u y = fun i => y * unitWeight u i := fun y => rfl
  rw [damped_eq_avg, damped_eq_avg, ← avg_sub]
  congr 1
  funext ω
  rw [e, e, addSum_const_mul, addSum_const_mul, lowInd, sub_mul]
  congr 1
  by_cases h : Alive d ω
  · rw [addSum_unitWeight_succ u h]; congr 3; ring
  · simp [ind, h]

/-- On survival from `d + 1`, the sum in the definition of the win probability is `u^d` times the
normalized sum. -/
theorem sum_eq_addSum {u : ℝ} (hu : 1 < u) {N d : ℕ} {ω : Fin N → Bool} (h : Alive (d + 1) ω) :
    ∑ t ∈ Finset.range (N + 1), u ^ (-(walk ω t)) =
      u ^ d * addSum (unitWeight u) (d + 1) ω := by
  have hu0 : u ≠ 0 := by linarith
  unfold addSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 := h t ht
  have e : ((pos (d + 1) ω t - 1 : ℕ) : ℤ) = d + walk ω t := by unfold pos; push_cast at h1 ⊢; omega
  unfold unitWeight
  rw [← zpow_natCast u⁻¹, e, inv_zpow', ← zpow_natCast u d, ← zpow_add₀ hu0]
  congr 1; ring

theorem unitWeight_nonneg {u : ℝ} (hu : 1 < u) (k : ℕ) : 0 ≤ unitWeight u k := by
  have := inv_mem hu; unfold unitWeight; have := this.1; positivity

theorem addSum_nonneg {N : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (k : ℕ) (ω : Fin N → Bool) :
    0 ≤ addSum w k ω := Finset.sum_nonneg fun _ _ => hw _

/-- The probability that the minimum is `-d` and the normalized sum is below `y`. -/
noncomputable def lowProb (u : ℝ) (N d : ℕ) (y : ℝ) : ℝ :=
  avg fun ω : Fin N → Bool => lowInd d ω * if addSum (unitWeight u) (d + 1) ω < y then 1 else 0

theorem card_eq_avg {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    (Nat.card {ω // P ω} : ℝ) / 2 ^ N = avg fun ω => if P ω then 1 else 0 := by
  unfold avg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast; rfl

/-- For `x ≤ u^K` the win probability is a sum over the values `-d` of the minimum with `d < K`. -/
theorem winProbAt_eq {u : ℝ} (hu : 1 < u) (N K : ℕ) {x : ℝ} (hx : x ≤ u ^ K) :
    winProbAt u x (N + 1) = ∑ d ∈ Finset.range K, lowProb u N d (x * u⁻¹ ^ d) := by
  classical
  have hu0 : 0 < u := by linarith
  unfold winProbAt lowProb
  rw [← avg_sum]
  refine (card_eq_avg (N := N)
    (fun ω => ∑ t ∈ Finset.range (N + 1), u ^ (-(walk ω t)) < x)).trans ?_
  congr 1
  funext ω
  have hT : ∀ d, lowInd d ω * (if addSum (unitWeight u) (d + 1) ω < x * u⁻¹ ^ d then 1 else 0) =
      lowInd d ω * if ∑ t ∈ Finset.range (N + 1), u ^ (-(walk ω t)) < x then 1 else 0 := by
    intro d
    by_cases h : Alive (d + 1) ω
    · congr 1
      have hp : 0 < u ^ d := pow_pos hu0 d
      have hiff : addSum (unitWeight u) (d + 1) ω < x * u⁻¹ ^ d ↔
          ∑ t ∈ Finset.range (N + 1), u ^ (-(walk ω t)) < x := by
        rw [sum_eq_addSum hu h, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hp, mul_comm]
      simp only [hiff]
    · have h2 : ¬ Alive d ω := fun h' => h h'.succ
      simp [lowInd, ind, h, h2]
  simp only [hT]
  rw [← Finset.sum_mul, sum_lowInd]
  by_cases hS : ∑ t ∈ Finset.range (N + 1), u ^ (-(walk ω t)) < x
  · have hA : Alive K ω := by
      intro t ht
      have h1 : u ^ (-(walk ω t)) < u ^ (K : ℤ) := by
        rw [zpow_natCast]
        refine lt_of_le_of_lt ?_ (hS.trans_le hx)
        exact Finset.single_le_sum (f := fun t => u ^ (-(walk ω t)))
          (fun t _ => (zpow_pos hu0 _).le) ht
      have := (zpow_lt_zpow_iff_right₀ hu).1 h1
      omega
    simp [hS, ind, hA]
  · rw [ite_eq_right hS, mul_zero]

/-- The survival probability equals the binomial expression `b_n`, for `n ≥ 1`. -/
theorem survProb_eq_centralWeight (n : ℕ) (hn : 1 ≤ n) : survProb n = centralWeight n := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  unfold survProb centralWeight
  refine (card_eq_avg (N := N) (fun ω => ∀ t ∈ Finset.range (N + 1), 0 ≤ walk ω t)).trans ?_
  rw [Nat.add_sub_cancel, ← stay_eq_choose, ← surv_one, surv_eq_avg]
  congr 1
  funext ω
  have : (∀ t ∈ Finset.range (N + 1), 0 ≤ walk ω t) ↔ Alive 1 ω :=
    forall₂_congr fun t _ => by push_cast; omega
  simp only [this, ind]

end LumpSumPeriodicCorrectionNeverConstant
