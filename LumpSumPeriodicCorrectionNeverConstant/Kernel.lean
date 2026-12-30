/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Choose.Central

/-!
# The simple walk and the walk killed at zero

`freeKer m a` is the probability that the simple walk is at `a` after `m` steps. The walk killed at
`0` lives on `1, 2, …`; its one-step operator is `killStep`, and the reflection principle gives its
kernel as a difference of two values of `freeKer`. States are shifted by one against the text of the
proof: the level `j ≥ 0` there is the state `j + 1` here.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

/-- The probability that the simple walk started at `0` is at `a` after `m` steps. -/
noncomputable def freeKer : ℕ → ℤ → ℝ
  | 0, a => if a = 0 then 1 else 0
  | m + 1, a => (freeKer m (a - 1) + freeKer m (a + 1)) / 2

theorem freeKer_succ (m : ℕ) (a : ℤ) :
    freeKer (m + 1) a = (freeKer m (a - 1) + freeKer m (a + 1)) / 2 := rfl

theorem freeKer_nonneg (m : ℕ) (a : ℤ) : 0 ≤ freeKer m a := by
  induction m generalizing a with
  | zero => unfold freeKer; split_ifs <;> norm_num
  | succ m ih => rw [freeKer_succ]; have := ih (a - 1); have := ih (a + 1); positivity

theorem freeKer_neg (m : ℕ) (a : ℤ) : freeKer m (-a) = freeKer m a := by
  induction m generalizing a with
  | zero => simp [freeKer]
  | succ m ih =>
    rw [freeKer_succ, freeKer_succ, show -a - 1 = -(a + 1) by ring,
      show -a + 1 = -(a - 1) by ring, ih, ih, add_comm]

theorem freeKer_add_two_le (m : ℕ) (a : ℤ) (ha : -1 ≤ a) : freeKer m (a + 2) ≤ freeKer m a := by
  induction m generalizing a with
  | zero =>
    have : a + 2 ≠ 0 := by omega
    simp only [freeKer, this, ite_false]
    split_ifs <;> norm_num
  | succ m ih =>
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h, show (-1 : ℤ) + 2 = - -1 by norm_num, freeKer_neg]
    · have h1 := ih (a - 1) (by omega)
      have h2 := ih (a + 1) (by omega)
      rw [freeKer_succ, freeKer_succ]
      rw [show a - 1 + 2 = a + 1 by ring] at h1
      rw [show a + 1 + 2 = a + 2 + 1 by ring] at h2
      rw [show a + 2 - 1 = a + 1 by ring]
      linarith

/-- The ballot identity `a P(S_{m+1} = a) = (m+1)/2 (P(S_m = a-1) - P(S_m = a+1))`. -/
theorem mul_freeKer_succ (m : ℕ) (a : ℤ) :
    (a : ℝ) * freeKer (m + 1) a = (m + 1) / 2 * (freeKer m (a - 1) - freeKer m (a + 1)) := by
  induction m generalizing a with
  | zero =>
    simp only [freeKer]
    rcases eq_or_ne a 1 with rfl | h1
    · norm_num
    rcases eq_or_ne a (-1) with rfl | h2
    · norm_num
    have e1 : a - 1 ≠ 0 := by omega
    have e2 : a + 1 ≠ 0 := by omega
    simp [e1, e2]
  | succ m ih =>
    have h1 := ih (a - 1)
    have h2 := ih (a + 1)
    rw [freeKer_succ (m + 1)]
    have e1 := freeKer_succ m (a - 1)
    have e2 := freeKer_succ m (a + 1)
    rw [show a - 1 + 1 = a by ring] at h1 e1
    rw [show a + 1 - 1 = a by ring] at h2 e2
    push_cast at h1 h2 ⊢
    linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 - (m + 1) / 2 * e1 + (m + 1) / 2 * e2

theorem freeKer_eq_zero (m : ℕ) (a : ℤ) (h : Odd ((m : ℤ) + a)) : freeKer m a = 0 := by
  induction m generalizing a with
  | zero =>
    have : a ≠ 0 := by rintro rfl; simp at h
    simp [freeKer, this]
  | succ m ih =>
    push_cast at h
    rw [freeKer_succ, ih, ih]
    · norm_num
    · rwa [show (m : ℤ) + (a + 1) = m + 1 + a by ring]
    · have := h.sub_even even_two
      rwa [show (m : ℤ) + 1 + a - 2 = m + (a - 1) by ring] at this

/-- The probability that the simple walk stays nonnegative for `m` steps. -/
noncomputable def stay (m : ℕ) : ℝ := freeKer m 0 + freeKer m 1

theorem stay_nonneg (m : ℕ) : 0 ≤ stay m := add_nonneg (freeKer_nonneg _ _) (freeKer_nonneg _ _)

theorem freeKer_le_stay (m : ℕ) (a : ℤ) : freeKer m a ≤ stay m := by
  have key : ∀ n : ℕ, freeKer m n ≤ stay m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · have := freeKer_nonneg m 1
        simp only [stay, Nat.cast_zero]; linarith
      · have := freeKer_nonneg m 0
        simp only [stay, zero_add, Nat.cast_one]; linarith
      · have := freeKer_add_two_le m n (by omega)
        push_cast
        rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]
        exact this.trans (ih n (by omega))
  rcases Int.natAbs_eq a with h | h
  · rw [h]; exact key _
  · rw [h, freeKer_neg]; exact key _

theorem stay_sub_succ (m : ℕ) : stay m - stay (m + 1) = freeKer (m + 1) 1 / (m + 1) := by
  have h := mul_freeKer_succ m 1
  have h1 : freeKer m (-1) = freeKer m 1 := freeKer_neg m 1
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hm]
  simp only [stay, freeKer_succ m 0]
  rw [Int.cast_one, one_mul] at h
  rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at h
  rw [show (0 : ℤ) - 1 = -1 by norm_num, zero_add, h1, h]
  have e := freeKer_succ m 1
  rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at e
  rw [h] at e
  linear_combination -((m : ℝ) + 1) * e

theorem stay_succ_le (m : ℕ) : stay (m + 1) ≤ stay m := by
  have h := stay_sub_succ m
  have : 0 ≤ freeKer (m + 1) 1 / ((m : ℝ) + 1) := div_nonneg (freeKer_nonneg _ _) (by positivity)
  linarith

theorem stay_antitone : Antitone stay := antitone_nat_of_succ_le stay_succ_le

theorem mul_stay_le (m : ℕ) : ((m : ℝ) + 1) * stay m ≤ (m + 2) * stay (m + 1) := by
  have h := stay_sub_succ m
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h1 : freeKer (m + 1) 1 ≤ stay (m + 1) := freeKer_le_stay _ _
  rw [eq_div_iff hm.ne'] at h
  nlinarith

theorem mul_stay_mono : Monotone fun m : ℕ => ((m : ℝ) + 1) * stay m :=
  monotone_nat_of_le_succ fun m => by
    have := mul_stay_le m
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    exact this

theorem stay_even (k : ℕ) : stay (2 * k + 2) = stay (2 * k + 1) := by
  have h := stay_sub_succ (2 * k + 1)
  rw [freeKer_eq_zero (2 * k + 1 + 1) 1 ⟨k + 1, by push_cast; ring⟩, zero_div] at h
  linarith

theorem stay_odd (k : ℕ) : (2 * (k : ℝ) + 2) * stay (2 * k + 1) = (2 * k + 1) * stay (2 * k) := by
  have h := stay_sub_succ (2 * k)
  have h0 : freeKer (2 * k + 1) 0 = 0 := freeKer_eq_zero _ _ ⟨k, by push_cast; ring⟩
  have h1 : freeKer (2 * k + 1) 1 = stay (2 * k + 1) := by simp [stay, h0]
  have hm : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [h1, eq_div_iff (by push_cast; exact hm)] at h
  push_cast at h
  linarith

theorem stay_zero : stay 0 = 1 := by simp [stay, freeKer]

theorem stay_two_step (k : ℕ) :
    (2 * (k : ℝ) + 2) * stay (2 * (k + 1)) = (2 * k + 1) * stay (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, stay_even, stay_odd]

theorem stay_pos (m : ℕ) : 0 < stay m := by
  induction m with
  | zero => rw [stay_zero]; norm_num
  | succ m ih =>
    have h := mul_stay_le m
    have : 0 < ((m : ℝ) + 1) * stay m := by positivity
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ m + 2 by positivity) hc]

theorem stay_sq_even_le (k : ℕ) : (2 * (k : ℝ) + 1) * stay (2 * k) ^ 2 ≤ 1 := by
  induction k with
  | zero => simp [stay_zero]
  | succ k ih =>
    have h := stay_two_step k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (2 * (k : ℝ) + 2) ^ 2 * stay (2 * (k + 1)) ^ 2 =
        (2 * k + 1) ^ 2 * stay (2 * k) ^ 2 := by rw [← mul_pow, h, mul_pow]
    push_cast
    have h3 : (0 : ℝ) < (2 * k + 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc (2 * (k : ℝ) + 2) ^ 2 * ((2 * ((k : ℝ) + 1) + 1) * stay (2 * (k + 1)) ^ 2)
        = (2 * (k : ℝ) + 3) * (2 * k + 1) * ((2 * k + 1) * stay (2 * k) ^ 2) := by
          linear_combination (2 * (k : ℝ) + 3) * h2
      _ ≤ (2 * (k : ℝ) + 3) * (2 * k + 1) * 1 := by gcongr
      _ ≤ (2 * (k : ℝ) + 2) ^ 2 * 1 := by nlinarith

theorem one_le_stay_sq_even (k : ℕ) : 1 ≤ 4 * ((k : ℝ) + 1) * stay (2 * (k + 1)) ^ 2 := by
  induction k with
  | zero =>
    have h := stay_two_step 0
    rw [mul_zero, stay_zero] at h
    have : stay (2 * (0 + 1)) = 1 / 2 := by norm_num at h ⊢; linarith
    rw [this]; norm_num
  | succ k ih =>
    have h := stay_two_step (k + 1)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 := congrArg (· ^ 2) h
    simp only [mul_pow] at h2
    push_cast at h2 ⊢
    have h3 : (0 : ℝ) < (2 * (k + 1) + 2) ^ 2 * (k + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc (2 * ((k : ℝ) + 1) + 2) ^ 2 * (k + 1) * 1 ≤
          (k + 2) * (2 * (k + 1) + 1) ^ 2 * 1 := by nlinarith
      _ ≤ (k + 2) * (2 * (k + 1) + 1) ^ 2 * (4 * (k + 1) * stay (2 * (k + 1)) ^ 2) := by gcongr
      _ = _ := by linear_combination -(4 * ((k : ℝ) + 1) * (k + 2)) * h2

theorem stay_sq_le (m : ℕ) : ((m : ℝ) + 1) * stay m ^ 2 ≤ 1 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have := stay_sq_even_le k; push_cast; exact this
  · have := stay_sq_even_le (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, stay_even] at this
    push_cast at this ⊢
    nlinarith [sq_nonneg (stay (2 * k + 1))]

theorem one_le_stay_sq (m : ℕ) : 1 ≤ 2 * ((m : ℝ) + 1) * stay m ^ 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · norm_num [stay_zero]
    · have := one_le_stay_sq_even k
      push_cast
      nlinarith [sq_nonneg (stay (2 * (k + 1)))]
  · have := one_le_stay_sq_even k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, stay_even] at this
    push_cast
    linarith

theorem stay_le (m : ℕ) : stay m ≤ 1 / √((m : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.2 h0)]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt h0.le]
  have := stay_sq_le m
  linarith

theorem le_stay (m : ℕ) : 1 / √(2 * ((m : ℝ) + 1)) ≤ stay m := by
  have h0 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.2 h0)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (stay_nonneg m) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt h0.le]
  have := one_le_stay_sq m
  linarith

/-- The survival probability is the central binomial expression. -/
theorem stay_eq_choose (m : ℕ) : stay m = (m.choose (m / 2) : ℝ) / 2 ^ m := by
  have even : ∀ k : ℕ, stay (2 * k) = (k.centralBinom : ℝ) / 2 ^ (2 * k) := by
    intro k
    induction k with
    | zero => simp [stay_zero]
    | succ k ih =>
      have h := stay_two_step k
      have hc : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
          2 * (2 * k + 1) * (k.centralBinom : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      rw [ih] at h
      have hk : (0 : ℝ) < 2 * k + 2 := by positivity
      refine mul_left_cancel₀ hk.ne' ?_
      rw [h, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      field_simp
      linear_combination -hc
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [even, Nat.centralBinom, show 2 * k / 2 = k by omega]
  · have h := even (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, stay_even] at h
    rw [h, show (2 * k + 1) / 2 = k by omega, Nat.centralBinom,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.choose_succ_succ,
      Nat.choose_symm_half k, show 2 * k + 2 = 2 * k + 1 + 1 by ring, pow_succ]
    push_cast
    field_simp
    ring

/-! ### The walk killed at zero -/

/-- One step of the walk on `1, 2, …` killed at `0`. -/
noncomputable def killStep (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (f (k + 2) + f k) / 2

theorem killStep_succ (f : ℕ → ℝ) (k : ℕ) : killStep f (k + 1) = (f (k + 2) + f k) / 2 := rfl

theorem killStep_mono {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) (k : ℕ) : killStep f k ≤ killStep g k := by
  rcases k with _ | k
  · exact le_rfl
  · rw [killStep_succ, killStep_succ]; have := h k; have := h (k + 2); linarith

theorem killStep_iterate_mono {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) (m k : ℕ) :
    killStep^[m] f k ≤ killStep^[m] g k := by
  induction m generalizing k with
  | zero => exact h k
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                 exact killStep_mono ih k

theorem killStep_add (f g : ℕ → ℝ) : killStep (fun k => f k + g k) =
    fun k => killStep f k + killStep g k := by
  funext k; rcases k with _ | k
  · simp [killStep]
  · simp only [killStep_succ]; ring

theorem killStep_mul (c : ℝ) (f : ℕ → ℝ) : killStep (fun k => c * f k) =
    fun k => c * killStep f k := by
  funext k; rcases k with _ | k
  · simp [killStep]
  · simp only [killStep_succ]; ring

theorem killStep_iterate_add (f g : ℕ → ℝ) (m : ℕ) : killStep^[m] (fun k => f k + g k) =
    fun k => killStep^[m] f k + killStep^[m] g k := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, killStep_add]

theorem killStep_iterate_mul (c : ℝ) (f : ℕ → ℝ) (m : ℕ) : killStep^[m] (fun k => c * f k) =
    fun k => c * killStep^[m] f k := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, killStep_mul]

theorem killStep_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (k : ℕ) :
    killStep (fun k => ∑ i ∈ s, f i k) k = ∑ i ∈ s, killStep (f i) k := by
  rcases k with _ | k
  · simp [killStep]
  · simp only [killStep_succ]
    rw [← Finset.sum_add_distrib, Finset.sum_div]

/-- The kernel of the walk killed at `0`, by the reflection principle. -/
noncomputable def killKer (m k i : ℕ) : ℝ := freeKer m ((k : ℤ) - i) - freeKer m ((k : ℤ) + i)

theorem killStep_iterate_eq_sum (f : ℕ → ℝ) (hf : f 0 = 0) (M m k : ℕ) (h : m + k ≤ M) :
    killStep^[m] f k = ∑ i ∈ Finset.Icc 1 M, killKer m k i * f i := by
  induction m generalizing k with
  | zero =>
    rw [Function.iterate_zero, id]
    have e : ∀ i ∈ Finset.Icc 1 M, killKer 0 k i * f i = if i = k then f k else 0 := by
      intro i hi
      have hi1 := (Finset.mem_Icc.1 hi).1
      have h2 : ¬ ((k : ℤ) + i = 0) := by omega
      simp only [killKer, freeKer, h2, ite_false, sub_zero]
      by_cases hik : i = k
      · subst hik; simp
      · have : ¬ ((k : ℤ) - i = 0) := by omega
        simp [this, hik]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · have : k = 0 := by
        by_contra hk0; exact hk (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [this, hf]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases k with _ | k
    · have : ∀ i ∈ Finset.Icc 1 M, killKer (m + 1) 0 i * f i = 0 := by
        intro i _
        simp only [killKer, Nat.cast_zero, zero_sub, zero_add, freeKer_neg, sub_self, zero_mul]
      rw [Finset.sum_eq_zero this]; rfl
    · rw [killStep_succ, ih (k + 2) (by omega), ih k (by omega), ← Finset.sum_add_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [killKer, freeKer_succ]
      push_cast
      rw [show (k : ℤ) + 1 - i - 1 = k - i by ring, show (k : ℤ) + 1 - i + 1 = k + 2 - i by ring,
        show (k : ℤ) + 1 + i - 1 = k + i by ring, show (k : ℤ) + 1 + i + 1 = k + 2 + i by ring]
      ring

theorem killKer_comm (m k i : ℕ) : killKer m k i = killKer m i k := by
  unfold killKer
  rw [show (k : ℤ) - i = -((i : ℤ) - k) by ring, freeKer_neg, add_comm (k : ℤ)]

theorem killKer_eq_sum (m : ℕ) {k i : ℕ} (h : k ≤ i) :
    killKer m k i = ∑ l ∈ Finset.range k,
      2 * ((i : ℝ) - k + 2 * l + 1) * freeKer (m + 1) ((i : ℤ) - k + 2 * l + 1) / (m + 1) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ l ∈ Finset.range k,
      2 * ((i : ℝ) - k + 2 * l + 1) * freeKer (m + 1) ((i : ℤ) - k + 2 * l + 1) / (m + 1) =
      freeKer m ((i : ℤ) - k + 2 * l) - freeKer m ((i : ℤ) - k + 2 * (l + 1 : ℕ)) := by
    intro l _
    have h := mul_freeKer_succ m ((i : ℤ) - k + 2 * l + 1)
    rw [show (i : ℤ) - k + 2 * l + 1 - 1 = i - k + 2 * l by ring,
      show (i : ℤ) - k + 2 * l + 1 + 1 = i - k + 2 * (l + 1 : ℕ) by push_cast; ring] at h
    push_cast at h ⊢
    rw [div_eq_iff hm]
    linear_combination 2 * h
  rw [Finset.sum_congr rfl e,
    Finset.sum_range_sub' (fun l : ℕ => freeKer m ((i : ℤ) - k + 2 * l)) k]
  unfold killKer
  rw [show (k : ℤ) - i = -((i : ℤ) - k) by ring, freeKer_neg]
  congr 2 <;> push_cast <;> ring

theorem killKer_nonneg (m k i : ℕ) : 0 ≤ killKer m k i := by
  wlog h : k ≤ i generalizing k i
  · rw [killKer_comm]; exact this i k (by omega)
  rw [killKer_eq_sum m h]
  refine Finset.sum_nonneg fun l _ => ?_
  have h1 : (k : ℝ) ≤ i := by exact_mod_cast h
  have := freeKer_nonneg (m + 1) ((i : ℤ) - k + 2 * l + 1)
  have h2 : (0 : ℝ) ≤ (i : ℝ) - k + 2 * l + 1 := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  positivity

/-- The kernel bound `p_m(k, i) ≤ 2 k i q(m+1) / (m+1)`. -/
theorem killKer_le (m k i : ℕ) : killKer m k i ≤ 2 * k * i * (stay (m + 1) / (m + 1)) := by
  wlog h : k ≤ i generalizing k i
  · rw [killKer_comm]; refine (this i k (by omega)).trans (le_of_eq ?_); ring
  have h1 : (k : ℝ) ≤ i := by exact_mod_cast h
  have hs : ∀ n : ℕ, ∑ l ∈ Finset.range n, ((i : ℝ) - k + 2 * l + 1) = n * (i - k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [killKer_eq_sum m h]
  calc _ ≤ ∑ l ∈ Finset.range k, ((i : ℝ) - k + 2 * l + 1) * (2 * (stay (m + 1) / (m + 1))) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h2 : (0 : ℝ) ≤ (i : ℝ) - k + 2 * l + 1 := by
          have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
          linarith
        have h3 := freeKer_le_stay (m + 1) ((i : ℤ) - k + 2 * l + 1)
        calc _ ≤ 2 * ((i : ℝ) - k + 2 * l + 1) * stay (m + 1) / (m + 1) := by gcongr
          _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, hs]; ring

/-! ### Survival from a general state -/

/-- The indicator of the live states `1, 2, …`. -/
noncomputable def live : ℕ → ℝ
  | 0 => 0
  | _ + 1 => 1

/-- The probability that the walk started at `k` is not killed within `m` steps. -/
noncomputable def surv (m : ℕ) : ℕ → ℝ := killStep^[m] live

/-- The probability that the minimum over `m` steps is exactly `-l`. -/
noncomputable def minProb (m l : ℕ) : ℝ := freeKer m l + freeKer m (l + 1)

theorem surv_eq_sum (m k : ℕ) : surv m k = ∑ l ∈ Finset.range k, minProb m l := by
  have stepE : ∀ m l : ℕ, minProb (m + 1) (l + 1) = (minProb m (l + 2) + minProb m l) / 2 := by
    intro m l
    simp only [minProb, freeKer_succ]
    push_cast
    rw [show (l : ℤ) + 1 - 1 = l by ring, show (l : ℤ) + 1 + 1 - 1 = l + 1 by ring,
      show (l : ℤ) + 1 + 1 = l + 2 by ring]
    ring
  have stepE0 : ∀ m : ℕ, minProb (m + 1) 0 = (minProb m 0 + minProb m 1) / 2 := by
    intro m
    simp only [minProb, freeKer_succ]
    push_cast
    norm_num
    rw [freeKer_neg]
    ring
  induction m generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [surv, live]
    · rw [Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp [surv, live, minProb, freeKer]
      · intro l _
        have h1 : ((l : ℤ) + 1) ≠ 0 := by omega
        have h2 : ((l : ℤ) + 1 + 1) ≠ 0 := by omega
        simp [minProb, freeKer, h1, h2]
  | succ m ih =>
    have e : surv (m + 1) = killStep (surv m) := Function.iterate_succ_apply' _ _ _
    rw [e]
    induction k with
    | zero => simp [killStep]
    | succ k ihk =>
      rw [Finset.sum_range_succ, ← ihk]
      rcases k with _ | k
      · rw [killStep_succ, stepE0, ih, ih, killStep]
        simp [Finset.sum_range_succ]
      · rw [killStep_succ, killStep_succ, stepE, ih, ih, ih, ih, Finset.sum_range_succ _ (k + 2),
          Finset.sum_range_succ _ k]
        ring

theorem minProb_zero (m : ℕ) : minProb m 0 = stay m := by simp [minProb, stay]

theorem minProb_nonneg (m l : ℕ) : 0 ≤ minProb m l :=
  add_nonneg (freeKer_nonneg _ _) (freeKer_nonneg _ _)

theorem surv_one (m : ℕ) : surv m 1 = stay m := by rw [surv_eq_sum]; simp [minProb_zero]

theorem minProb_succ_le (m l : ℕ) : minProb m (l + 1) ≤ minProb m l := by
  have := freeKer_add_two_le m l (by omega)
  unfold minProb
  push_cast
  rw [show (l : ℤ) + 1 + 1 = l + 2 by ring]
  linarith

theorem minProb_antitone (m : ℕ) : Antitone (minProb m) := antitone_nat_of_succ_le (minProb_succ_le m)

theorem minProb_le (m l : ℕ) : minProb m l ≤ stay m := by
  rw [← minProb_zero]; exact minProb_antitone m (Nat.zero_le l)

theorem le_minProb (m l : ℕ) :
    stay m * (1 - ((l : ℝ) + 1) ^ 2 / (m + 1)) ≤ minProb m l := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hd : ∀ i : ℕ, minProb m i - minProb m (i + 1) ≤ 2 * ((i : ℝ) + 1) * (stay m / (m + 1)) := by
    intro i
    have h := mul_freeKer_succ m (i + 1)
    rw [show (i : ℤ) + 1 - 1 = i by ring, show (i : ℤ) + 1 + 1 = i + 2 by ring] at h
    have h1 := (freeKer_le_stay (m + 1) (i + 1)).trans (stay_succ_le m)
    have e : minProb m i - minProb m (i + 1) = freeKer m i - freeKer m (i + 2) := by
      unfold minProb; push_cast; rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]; ring
    rw [e]
    have h2 : freeKer m i - freeKer m (i + 2) =
        2 * ((i : ℝ) + 1) * (freeKer (m + 1) (i + 1) / (m + 1)) := by
      push_cast at h
      field_simp
      linear_combination -2 * h
    rw [h2]
    gcongr
  have hs : ∀ l : ℕ, stay m - minProb m l ≤ (l : ℝ) * (l + 1) * (stay m / (m + 1)) := by
    intro l
    induction l with
    | zero => simp [minProb_zero]
    | succ l ih => have := hd l; push_cast; linarith
  have h := hs l
  have hq : 0 ≤ stay m / (m + 1) := div_nonneg (stay_nonneg m) hm.le
  have h3 : (l : ℝ) * (l + 1) ≤ ((l : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hq
  have h5 : stay m * (1 - ((l : ℝ) + 1) ^ 2 / (m + 1)) =
      stay m - ((l : ℝ) + 1) ^ 2 * (stay m / (m + 1)) := by ring
  linarith

theorem surv_nonneg (m k : ℕ) : 0 ≤ surv m k := by
  rw [surv_eq_sum]; exact Finset.sum_nonneg fun l _ => minProb_nonneg m l

theorem surv_le (m k : ℕ) : surv m k ≤ k * stay m := by
  rw [surv_eq_sum]
  calc _ ≤ ∑ _l ∈ Finset.range k, stay m := Finset.sum_le_sum fun l _ => minProb_le m l
    _ = _ := by simp

theorem le_surv (m k : ℕ) : stay m * (k - (k : ℝ) ^ 3 / (m + 1)) ≤ surv m k := by
  rw [surv_eq_sum]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc stay m * (k - (k : ℝ) ^ 3 / (m + 1))
      = ∑ _l ∈ Finset.range k, stay m * (1 - (k : ℝ) ^ 2 / (m + 1)) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l hl => le_trans ?_ (le_minProb m l)
      have : (l : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hl
      have := stay_nonneg m
      gcongr

/-- The survival probability divided by the starting state is nonincreasing in the state. -/
theorem mul_surv_succ_le (m k : ℕ) : (k : ℝ) * surv m (k + 1) ≤ (k + 1) * surv m k := by
  have h : (k : ℝ) * minProb m k ≤ surv m k := by
    rw [surv_eq_sum]
    calc (k : ℝ) * minProb m k = ∑ _l ∈ Finset.range k, minProb m k := by simp
      _ ≤ _ := Finset.sum_le_sum fun l hl =>
        minProb_antitone m (Finset.mem_range.1 hl).le
  have e : surv m (k + 1) = surv m k + minProb m k := by
    rw [surv_eq_sum, surv_eq_sum, Finset.sum_range_succ]
  rw [e]; linarith

end LumpSumPeriodicCorrectionNeverConstant
