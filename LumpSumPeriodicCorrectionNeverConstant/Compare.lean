/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Kernel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The damped walk compared with its stationary solution

`damped w N k` is the expectation of `exp (-∑_{t ≤ N} w (X_t))` over the walk started at `k` and
killed at `0`. For a stationary solution `G` in the sense of the structure `Stationary`, the
quotient `damped w N k / stay N` differs from `G k` by at most a constant times `k^3 / √(N+1)`. Under
the conditions of `moment_le`, the bound `conv_potential_le` for convolutions also bounds the first
moment of an additive functional.
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

/-! ### Convolution sums -/

theorem sum_inv_sqrt_le (n : ℕ) : ∑ a ∈ Finset.range n, 1 / √((a : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have ht : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have ht2 : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    push_cast
    have : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √(n : ℝ) := by
      rw [div_le_iff₀ ht]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))]
    linarith

theorem sum_inv_mul_sqrt_le (n : ℕ) :
    ∑ a ∈ Finset.range n, 1 / (((a : ℝ) + 1) * √((a : ℝ) + 1)) ≤ 3 := by
  have key : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), 1 / (((a : ℝ) + 1) * √((a : ℝ) + 1)) ≤
      3 - 2 / √((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      set s := √((n : ℝ) + 1) with hs
      set t := √((n : ℝ) + 1 + 1) with ht
      have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
      have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
      have ht2 : t ^ 2 = n + 1 + 1 := Real.sq_sqrt (by positivity)
      have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
      have h1 : 1 / (((n : ℝ) + 1 + 1) * t) ≤ 2 / s - 2 / t := by
        rw [← ht2, div_sub_div _ _ hs0.ne' ht0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (t - s) * (t + s) = 1 := by nlinarith
        have h3 : 0 ≤ t - s := by linarith
        have h4 : s * (t + s) ≤ 2 * t ^ 2 := by nlinarith
        have h5 : 1 * (s * t) = s * t * ((t - s) * (t + s)) := by rw [h2]; ring
        rw [h5]
        have : s * t * ((t - s) * (t + s)) = (s * (t + s)) * (t * (t - s)) := by ring
        rw [this]
        have h6 : 0 ≤ t * (t - s) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h4 h6]
      linarith
  rcases n with _ | n
  · simp
  · refine (key n).trans ?_
    have : 0 ≤ 2 / √((n : ℝ) + 1) := by positivity
    linarith

/-- The weight in the kernel bound `killKer_le`. -/
noncomputable def wt (m : ℕ) : ℝ := stay (m + 1) / (m + 1)

theorem wt_nonneg (m : ℕ) : 0 ≤ wt m := div_nonneg (stay_nonneg _) (by positivity)

theorem wt_le (m : ℕ) : wt m ≤ 1 / (((m : ℝ) + 1) * √((m : ℝ) + 1)) := by
  have h := (stay_succ_le m).trans (stay_le m)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold wt
  rw [div_le_iff₀ hm]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem inv_sqrt_le_stay (N : ℕ) : 1 / √((N : ℝ) + 1) ≤ 2 * stay N := by
  have h := le_stay N
  rw [Real.sqrt_mul (by norm_num)] at h
  have h2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  calc 1 / √((N : ℝ) + 1) = √2 * (1 / (√2 * √((N : ℝ) + 1))) := by field_simp
    _ ≤ √2 * stay N := by gcongr
    _ ≤ 2 * stay N := by have := stay_nonneg N; gcongr

/-- Terms with `2 (N - m + 1) < N + 1`. -/
theorem late_term {N m : ℕ} (hm : m ≤ N) (h : 2 * ((N - m : ℕ) + 1 : ℝ) < N + 1) :
    stay (N - m) * wt m ≤ stay N / (N + 1) * (8 / √((N - m : ℕ) + 1 : ℝ)) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ha : ((N : ℝ) + 1) / 2 ≤ (m : ℝ) + 1 := by
    rw [Nat.cast_sub hm] at h; linarith
  have ha0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsa : √((N : ℝ) + 1) / 2 ≤ √((m : ℝ) + 1) := by
    rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num),
      ← Real.sqrt_mul ha0.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hn
  have h1 : wt m ≤ 4 / (N + 1) * (1 / √((N : ℝ) + 1)) := by
    refine (wt_le m).trans ?_
    calc 1 / (((m : ℝ) + 1) * √((m : ℝ) + 1)) ≤ 1 / (((N : ℝ) + 1) / 2 * (√((N : ℝ) + 1) / 2)) := by
          gcongr
      _ = _ := by field_simp; norm_num
  have h2 := stay_le (N - m)
  have h3 := inv_sqrt_le_stay N
  calc stay (N - m) * wt m
      ≤ 1 / √((N - m : ℕ) + 1 : ℝ) * (4 / (N + 1) * (2 * stay N)) := by
        refine mul_le_mul h2 (h1.trans ?_) (wt_nonneg m) (by positivity)
        gcongr
    _ = _ := by ring

theorem sum_reflect_inv_sqrt (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), 1 / √((N - m : ℕ) + 1 : ℝ) ≤ 2 * √((N : ℝ) + 1) := by
  have h := sum_inv_sqrt_le (N + 1)
  rw [← Finset.sum_range_reflect] at h
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun m _ => rfl

theorem conv_diff_le (N : ℕ) : ∑ m ∈ Finset.range (N + 1), (stay (N - m) - stay N) * wt m ≤
    20 * (stay N / √((N : ℝ) + 1)) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hq := stay_nonneg N
  have hterm : ∀ m ∈ Finset.range (N + 1), (stay (N - m) - stay N) * wt m ≤
      stay N / (N + 1) * (2 * (1 / √((m : ℝ) + 1)) + 8 * (1 / √((N - m : ℕ) + 1 : ℝ))) := by
    intro m hm
    have hm' : m ≤ N := by have := Finset.mem_range.1 hm; omega
    have hb0 : (0 : ℝ) < (N - m : ℕ) + 1 := by positivity
    have ha0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsa : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 ha0
    rcases lt_or_ge (2 * ((N - m : ℕ) + 1 : ℝ)) (N + 1) with h | h
    · have h1 := late_term hm' h
      have h2 : 0 ≤ stay N * wt m := mul_nonneg hq (wt_nonneg m)
      have h3 : 0 ≤ stay N / (N + 1) * (2 * (1 / √((m : ℝ) + 1))) := by positivity
      calc _ ≤ stay (N - m) * wt m := by linarith
        _ ≤ _ := h1
        _ ≤ _ := by rw [mul_add]; have : stay N / (N + 1) * (8 / √((N - m : ℕ) + 1 : ℝ)) =
                      stay N / (N + 1) * (8 * (1 / √((N - m : ℕ) + 1 : ℝ))) := by ring
                    linarith
    · have h1 := mul_stay_mono (Nat.sub_le N m)
      simp only at h1
      have e : ((N - m : ℕ) : ℝ) = N - m := Nat.cast_sub hm'
      have h2 : stay (N - m) - stay N ≤ stay N * (2 * ((m : ℝ) + 1) / (N + 1)) := by
        have h3 : (stay (N - m) - stay N) * ((N - m : ℕ) + 1 : ℝ) ≤ stay N * (m + 1) := by
          rw [e] at h1 ⊢; nlinarith
        have h4 : 0 ≤ stay (N - m) - stay N := by
          have := stay_antitone (Nat.sub_le N m); linarith
        rw [← mul_div_assoc, le_div_iff₀ hn]
        nlinarith
      calc _ ≤ stay N * (2 * ((m : ℝ) + 1) / (N + 1)) * (1 / (((m : ℝ) + 1) * √((m : ℝ) + 1))) :=
            mul_le_mul h2 (wt_le m) (wt_nonneg m) (by positivity)
        _ = stay N / (N + 1) * (2 * (1 / √((m : ℝ) + 1))) := by field_simp
        _ ≤ _ := by
            gcongr
            have : 0 ≤ 8 * (1 / √((N - m : ℕ) + 1 : ℝ)) := by positivity
            linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_inv_sqrt_le (N + 1)
  have h2 := sum_reflect_inv_sqrt N
  push_cast at h1
  have hsq : √((N : ℝ) + 1) * √((N : ℝ) + 1) = N + 1 := Real.mul_self_sqrt hn.le
  calc _ ≤ stay N / (N + 1) * (2 * (2 * √((N : ℝ) + 1)) + 8 * (2 * √((N : ℝ) + 1))) := by gcongr
    _ = 20 * (stay N * (√((N : ℝ) + 1) / (√((N : ℝ) + 1) * √((N : ℝ) + 1)))) := by
        rw [hsq]; ring
    _ = _ := by field_simp

theorem conv_small_le (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), stay (N - m) / √((N - m : ℕ) + 1 : ℝ) * wt m ≤
      28 * (stay N / √((N : ℝ) + 1)) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hq := stay_nonneg N
  have hterm : ∀ m ∈ Finset.range (N + 1), stay (N - m) / √((N - m : ℕ) + 1 : ℝ) * wt m ≤
      stay N / √((N : ℝ) + 1) * (4 * (1 / (((m : ℝ) + 1) * √((m : ℝ) + 1)))) +
        stay N / (N + 1) * (8 * (1 / √((N - m : ℕ) + 1 : ℝ))) := by
    intro m hm
    have hm' : m ≤ N := by have := Finset.mem_range.1 hm; omega
    have hb0 : (0 : ℝ) < (N - m : ℕ) + 1 := by positivity
    have ha0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsb : 0 < √((N - m : ℕ) + 1 : ℝ) := Real.sqrt_pos.2 hb0
    rcases lt_or_ge (2 * ((N - m : ℕ) + 1 : ℝ)) (N + 1) with h | h
    · have h1 := late_term hm' h
      have h3 : 0 ≤ stay N / √((N : ℝ) + 1) * (4 * (1 / (((m : ℝ) + 1) * √((m : ℝ) + 1)))) := by
        positivity
      have h4 : (1 : ℝ) ≤ √((N - m : ℕ) + 1 : ℝ) := by
        rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ (N - m : ℕ) := Nat.cast_nonneg _; linarith
      have h5 : stay (N - m) / √((N - m : ℕ) + 1 : ℝ) ≤ stay (N - m) :=
        div_le_self (stay_nonneg _) h4
      have h6 := mul_le_mul_of_nonneg_right h5 (wt_nonneg m)
      have e : stay N / (N + 1) * (8 / √((N - m : ℕ) + 1 : ℝ)) =
        stay N / (N + 1) * (8 * (1 / √((N - m : ℕ) + 1 : ℝ))) := by ring
      linarith
    · have h1 := mul_stay_mono (Nat.sub_le N m)
      simp only at h1
      have h2 : stay (N - m) ≤ 2 * stay N := by
        have := stay_nonneg (N - m)
        nlinarith
      have h3 : √((N : ℝ) + 1) / 2 ≤ √((N - m : ℕ) + 1 : ℝ) := by
        rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num),
          ← Real.sqrt_mul hb0.le]
        exact Real.sqrt_le_sqrt (by linarith)
      have h4 : 0 ≤ stay N / (N + 1) * (8 * (1 / √((N - m : ℕ) + 1 : ℝ))) := by positivity
      calc _ ≤ 2 * stay N / (√((N : ℝ) + 1) / 2) * (1 / (((m : ℝ) + 1) * √((m : ℝ) + 1))) := by
            refine mul_le_mul ?_ (wt_le m) (wt_nonneg m) (by positivity)
            gcongr
        _ = stay N / √((N : ℝ) + 1) * (4 * (1 / (((m : ℝ) + 1) * √((m : ℝ) + 1)))) := by
            field_simp
            ring
        _ ≤ _ := by linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h1 := sum_inv_mul_sqrt_le (N + 1)
  have h2 := sum_reflect_inv_sqrt N
  have hsq : √((N : ℝ) + 1) * √((N : ℝ) + 1) = N + 1 := Real.mul_self_sqrt hn.le
  calc _ ≤ stay N / √((N : ℝ) + 1) * (4 * 3) +
        stay N / (N + 1) * (8 * (2 * √((N : ℝ) + 1))) := by gcongr
    _ = stay N / √((N : ℝ) + 1) * (4 * 3) +
        16 * (stay N * (√((N : ℝ) + 1) / (√((N : ℝ) + 1) * √((N : ℝ) + 1)))) := by rw [hsq]; ring
    _ = _ := by field_simp; norm_num

/-! ### Potentials of summable functions -/

theorem killStep_iterate_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (m k : ℕ) :
    0 ≤ killStep^[m] f k := by
  induction m generalizing k with
  | zero => exact hf k
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases k with _ | k
    · exact le_rfl
    · rw [killStep_succ]; have := ih k; have := ih (k + 2); positivity

theorem killStep_iterate_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (h0 : f 0 = 0)
    (hs : Summable fun i : ℕ => (i : ℝ) * f i) (m k : ℕ) :
    killStep^[m] f k ≤ 2 * k * (∑' i : ℕ, (i : ℝ) * f i) * wt m := by
  rw [killStep_iterate_eq_sum f h0 (m + k) m k le_rfl]
  calc _ ≤ ∑ i ∈ Finset.Icc 1 (m + k), 2 * k * wt m * ((i : ℝ) * f i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc _ ≤ 2 * k * i * (stay (m + 1) / (m + 1)) * f i :=
              mul_le_mul_of_nonneg_right (killKer_le m k i) (hf i)
          _ = _ := by unfold wt; ring
    _ = 2 * k * wt m * ∑ i ∈ Finset.Icc 1 (m + k), (i : ℝ) * f i := by rw [Finset.mul_sum]
    _ ≤ 2 * k * wt m * ∑' i : ℕ, (i : ℝ) * f i := by
        have := wt_nonneg m
        gcongr
        exact hs.sum_le_tsum _ fun i _ => mul_nonneg (Nat.cast_nonneg i) (hf i)
    _ = _ := by ring

/-- Let `f ≥ 0` with `f 0 = 0` and `∑ i f(i)` convergent. If the potential of `f` at `k` up to time `N` is
at most `B`, its version with the weights `stay (N - m)` is at most `stay N * (B + C k / √(N+1))`, with
`C = 40 ∑ i f(i)`. -/
theorem conv_potential_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (h0 : f 0 = 0)
    (hs : Summable fun i : ℕ => (i : ℝ) * f i) (N k : ℕ) {B : ℝ}
    (hB : ∑ m ∈ Finset.range (N + 1), killStep^[m] f k ≤ B) :
    ∑ m ∈ Finset.range (N + 1), stay (N - m) * killStep^[m] f k ≤
      stay N * (B + 40 * (∑' i : ℕ, (i : ℝ) * f i) * k / √((N : ℝ) + 1)) := by
  set F := ∑' i : ℕ, (i : ℝ) * f i with hF
  have hF0 : 0 ≤ F := tsum_nonneg fun i => mul_nonneg (Nat.cast_nonneg i) (hf i)
  have h1 : ∑ m ∈ Finset.range (N + 1), stay (N - m) * killStep^[m] f k =
      stay N * ∑ m ∈ Finset.range (N + 1), killStep^[m] f k +
        ∑ m ∈ Finset.range (N + 1), (stay (N - m) - stay N) * killStep^[m] f k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ m ∈ Finset.range (N + 1), (stay (N - m) - stay N) * killStep^[m] f k ≤
      2 * k * F * (20 * (stay N / √((N : ℝ) + 1))) := by
    calc _ ≤ ∑ m ∈ Finset.range (N + 1), 2 * k * F * ((stay (N - m) - stay N) * wt m) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h3 : 0 ≤ stay (N - m) - stay N := by
            have := stay_antitone (Nat.sub_le N m); linarith
          calc _ ≤ (stay (N - m) - stay N) * (2 * k * F * wt m) :=
                mul_le_mul_of_nonneg_left (killStep_iterate_le hf h0 hs m k) h3
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (conv_diff_le N) (by positivity)
  rw [h1]
  calc _ ≤ stay N * B + 2 * k * F * (20 * (stay N / √((N : ℝ) + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hB (stay_nonneg N)) h2
    _ = _ := by ring

theorem killStep_id : killStep (fun k : ℕ => (k : ℝ)) = fun k : ℕ => (k : ℝ) := by
  funext k; rcases k with _ | k
  · simp [killStep]
  · rw [killStep_succ]; push_cast; ring

theorem killStep_iterate_id (m : ℕ) : killStep^[m] (fun k : ℕ => (k : ℝ)) = fun k : ℕ => (k : ℝ) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, killStep_id]

/-- If `killStep g = g - f` and `g ≥ 0`, then `g` bounds the potential of `f`. -/
theorem potential_le {f g : ℕ → ℝ} (h : ∀ k, killStep g k + f k = g k) (hg : ∀ k, 0 ≤ g k)
    (M k : ℕ) : ∑ m ∈ Finset.range M, killStep^[m] f k ≤ g k := by
  have key : ∀ M k, killStep^[M] g k + ∑ m ∈ Finset.range M, killStep^[m] f k = g k := by
    intro M
    induction M with
    | zero => intro k; simp
    | succ M ih =>
      intro k
      rw [Finset.sum_range_succ, ← ih k, Function.iterate_succ_apply]
      have e : g = fun k => killStep g k + f k := funext fun k => (h k).symm
      have e2 : killStep^[M] g k = killStep^[M] (killStep g) k + killStep^[M] f k := by
        conv_lhs => rw [e]
        rw [killStep_iterate_add]
      rw [e2]; ring
  have := key M k
  have := killStep_iterate_nonneg hg M k
  linarith

/-! ### The damped walk -/

/-- One step of the killed walk, damped by the factor `exp (-w k)`. -/
noncomputable def dampStep (w f : ℕ → ℝ) (k : ℕ) : ℝ := Real.exp (-w k) * killStep f k

/-- The expectation of `exp (-∑_{t=0}^{N} w (X_t))` on survival, for the walk started at `k`. -/
noncomputable def damped (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => Real.exp (-w k) * live k
  | N + 1 => dampStep w (damped w N)

theorem live_nonneg (k : ℕ) : 0 ≤ live k := by rcases k with _ | k <;> simp [live]

theorem dampStep_nonneg (w : ℕ → ℝ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (k : ℕ) :
    0 ≤ dampStep w f k :=
  mul_nonneg (Real.exp_nonneg _) (killStep_iterate_nonneg hf 1 k)

theorem damped_nonneg (w : ℕ → ℝ) (N k : ℕ) : 0 ≤ damped w N k := by
  induction N generalizing k with
  | zero => exact mul_nonneg (Real.exp_nonneg _) (live_nonneg k)
  | succ N ih => exact dampStep_nonneg w ih k

/-- Duhamel's formula for the damped walk. -/
theorem damped_duhamel (w : ℕ → ℝ) (N k : ℕ) :
    damped w N k + ∑ m ∈ Finset.range (N + 1),
      killStep^[m] (fun i => (Real.exp (w i) - 1) * damped w (N - m) i) k = surv N k := by
  have hexp : ∀ k, Real.exp (w k) * Real.exp (-w k) = 1 := fun k => by
    rw [← Real.exp_add]; simp
  induction N generalizing k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, damped, surv,
      Nat.sub_zero]
    linear_combination live k * hexp k
  | succ N ih =>
    have e : surv (N + 1) k = killStep (surv N) k := by
      unfold surv; rw [Function.iterate_succ_apply']
    have e2 : surv N = fun k => damped w N k + ∑ m ∈ Finset.range (N + 1),
        killStep^[m] (fun i => (Real.exp (w i) - 1) * damped w (N - m) i) k :=
      funext fun k => (ih k).symm
    rw [e, e2, killStep_add]
    beta_reduce
    rw [killStep_sum, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Function.iterate_zero, id, Nat.add_sub_add_right,
      Function.iterate_succ_apply']
    have h3 : damped w (N + 1) k = Real.exp (-w k) * killStep (damped w N) k := rfl
    rw [h3]
    linear_combination killStep (damped w N) k * hexp k

/-- The data of a stationary solution: a weight `w ≥ 0` for which `∑ i (e^{w i} - 1) i` converges, and
`G = dampStep w G` with `0 ≤ G k ≤ k` and `k - G k ≤ C₀`. -/
structure Stationary (w G : ℕ → ℝ) (C₀ : ℝ) : Prop where
  w_nonneg : ∀ k, 0 ≤ w k
  summ : Summable fun i : ℕ => (i : ℝ) * ((Real.exp (w i) - 1) * i)
  eqn : ∀ k, G k = dampStep w G k
  nonneg : ∀ k, 0 ≤ G k
  le : ∀ k, G k ≤ k
  defect : ∀ k : ℕ, (k : ℝ) - G k ≤ C₀

namespace Stationary

variable {w G : ℕ → ℝ} {C₀ : ℝ} (h : Stationary w G C₀)
include h

theorem zero : G 0 = 0 := by rw [h.eqn 0]; simp [dampStep, killStep]

theorem C_nonneg : 0 ≤ C₀ := by have := h.defect 0; rw [h.zero] at this; simpa using this

theorem two_mul (k : ℕ) : 2 * G (k + 1) = Real.exp (-w (k + 1)) * (G (k + 2) + G k) := by
  rw [h.eqn (k + 1), dampStep, killStep_succ]; ring

/-- `G k / k` is nondecreasing. -/
theorem ratio (k : ℕ) : ((k : ℝ) + 1) * G k ≤ k * G (k + 1) := by
  induction k with
  | zero => rw [h.zero]; simp
  | succ k ih =>
    have h1 := h.two_mul k
    have h2 : Real.exp (-w (k + 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := h.w_nonneg (k + 1); linarith
    have h3 : 2 * G (k + 1) ≤ G (k + 2) + G k := by
      have h4 : 0 ≤ G (k + 2) + G k := add_nonneg (h.nonneg _) (h.nonneg _)
      nlinarith
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

theorem ratio_two (k : ℕ) : ((k : ℝ) + 2) * G k ≤ k * G (k + 2) := by
  have h1 := h.ratio k
  have h2 := h.ratio (k + 1)
  push_cast at h2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : ((k : ℝ) + 1) * (((k : ℝ) + 2) * G k) ≤ (k + 1) * (k * G (k + 2)) := by nlinarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- `G k` times the normalized survival probability is a supersolution. -/
theorem super (N k : ℕ) : dampStep w (fun k => G k * surv N k / k) k ≤
    G k * surv (N + 1) k / k := by
  rcases k with _ | k
  · simp [dampStep, killStep]
  · have e : surv (N + 1) (k + 1) = (surv N (k + 2) + surv N k) / 2 := by
      unfold surv; rw [Function.iterate_succ_apply', killStep_succ]
    have h1 := h.two_mul k
    have h2 := h.ratio_two k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set E := Real.exp (-w (k + 1)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    set a := surv N (k + 2) / ((k : ℝ) + 2) with ha
    have ha1 : surv N (k + 2) = (k + 2) * a := by rw [ha]; field_simp
    have hG : G (k + 1) = E * (G (k + 2) + G k) / 2 := by linarith
    rw [dampStep, killStep_succ, e, ← hE, hG]
    push_cast
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [h.zero, ha1]
      have : surv N 0 = 0 := by rw [surv_eq_sum]; simp
      rw [this]
      push_cast
      apply le_of_eq
      field_simp
      ring
    · have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
      set b := surv N k / (k : ℝ) with hb
      have hb1 : surv N k = k * b := by rw [hb]; field_simp
      have hab : a ≤ b := by
        have h3 := mul_surv_succ_le N k
        have h4 := mul_surv_succ_le N (k + 1)
        push_cast at h4
        rw [ha, hb, div_le_div_iff₀ (by positivity) hk1]
        have h5 : ((k : ℝ) + 1) * (surv N (k + 2) * k) ≤ (k + 1) * (surv N k * (k + 2)) := by
          rw [show k + 1 + 1 = k + 2 by ring] at h4
          nlinarith
        exact le_of_mul_le_mul_left h5 (by positivity)
      rw [ha1, hb1]
      have e1 : E * ((G (k + 2) * (((k : ℝ) + 2) * a) / (k + 2) + G k * (k * b) / k) / 2) =
          E / 2 * (G (k + 2) * a + G k * b) := by field_simp
      have e2 : E * (G (k + 2) + G k) / 2 * ((((k : ℝ) + 2) * a + k * b) / 2) / (k + 1) =
          E / 2 * ((G (k + 2) + G k) * ((k + 2) * a + k * b) / (2 * (k + 1))) := by field_simp
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2)]

end Stationary

theorem killStep_inv_le (N k : ℕ) : killStep^[N] (fun i => 1 / (i : ℝ)) k ≤
    5 * (k * (stay N / √((N : ℝ) + 1))) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set R : ℕ := Nat.sqrt N + 1 with hR
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hR1 : √((N : ℝ) + 1) ≤ R := by
    rw [Real.sqrt_le_left hR0.le]
    have : N + 1 ≤ R ^ 2 := by rw [hR]; have := Nat.lt_succ_sqrt N; rw [sq]; exact this
    exact_mod_cast this
  have hR2 : (R : ℝ) ≤ 2 * √((N : ℝ) + 1) := by
    have h1 : ((Nat.sqrt N : ℕ) : ℝ) ≤ √((N : ℝ) + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := Nat.sqrt_le' N
      have : ((Nat.sqrt N : ℕ) : ℝ) ^ 2 ≤ N := by exact_mod_cast this
      linarith
    have h2 : (1 : ℝ) ≤ √((N : ℝ) + 1) := by
      rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
    rw [hR]; push_cast; linarith
  have hs0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hc0 : 0 ≤ stay (N + 1) / ((N : ℝ) + 1) := div_nonneg (stay_nonneg _) hn.le
  rw [killStep_iterate_eq_sum _ (by simp) (N + k) N k le_rfl]
  have hterm : ∀ i ∈ Finset.Icc 1 (N + k), killKer N k i * (1 / (i : ℝ)) ≤
      1 / R * (killKer N k i * live i) +
        if i ∈ Finset.Icc 1 R then 2 * k * (stay (N + 1) / ((N : ℝ) + 1)) else 0 := by
    intro i hi
    have hi1 := (Finset.mem_Icc.1 hi).1
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
    have hl : live i = 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rfl
    have hp := killKer_nonneg N k i
    rw [hl, mul_one]
    split_ifs with h
    · have h1 := killKer_le N k i
      have h2 : killKer N k i * (1 / (i : ℝ)) ≤ 2 * k * (stay (N + 1) / ((N : ℝ) + 1)) := by
        rw [mul_one_div, div_le_iff₀ hi0]
        linarith
      have h3 : 0 ≤ 1 / (R : ℝ) * killKer N k i := by positivity
      linarith
    · have h1 : (R : ℝ) ≤ i := by
        have : R < i := by
          by_contra hc; exact h (Finset.mem_Icc.2 ⟨hi1, by omega⟩)
        exact_mod_cast this.le
      rw [add_zero, mul_comm]
      gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← killStep_iterate_eq_sum live rfl (N + k) N k le_rfl]
  have h2 : ∑ i ∈ Finset.Icc 1 (N + k), (if i ∈ Finset.Icc 1 R then
      2 * k * (stay (N + 1) / ((N : ℝ) + 1)) else 0) ≤ R * (2 * k * (stay (N + 1) / (N + 1))) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.filter (· ∈ Finset.Icc 1 R) (Finset.Icc 1 (N + k))).card ≤ R := by
      calc _ ≤ (Finset.Icc 1 R).card := Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
        _ = R := by simp
    gcongr
  have h3 := surv_le N k
  have hq := stay_nonneg N
  have hsq : √((N : ℝ) + 1) * √((N : ℝ) + 1) = N + 1 := Real.mul_self_sqrt hn.le
  have h4 : stay (N + 1) / ((N : ℝ) + 1) ≤ stay N / √((N : ℝ) + 1) / √((N : ℝ) + 1) := by
    rw [div_div, hsq]; have := stay_succ_le N; gcongr
  calc _ ≤ 1 / √((N : ℝ) + 1) * (k * stay N) +
        2 * √((N : ℝ) + 1) * (2 * k * (stay N / √((N : ℝ) + 1) / √((N : ℝ) + 1))) := by
        refine add_le_add ?_ (h2.trans ?_)
        · exact mul_le_mul (by gcongr) h3 (surv_nonneg N k) (by positivity)
        · gcongr
    _ = _ := by field_simp; norm_num

namespace Stationary

variable {w G : ℕ → ℝ} {C₀ : ℝ} (h : Stationary w G C₀)
include h

theorem damped_le (N k : ℕ) :
    damped w N k ≤ stay N * (G k + 5 * C₀ * k / √((N : ℝ) + 1)) := by
  -- split the start into `G i / i` and a remainder of order `1 / i`
  have key : ∀ N k, damped w N k ≤ G k * surv N k / k + C₀ * killStep^[N] (fun i => 1 / (i : ℝ)) k := by
    intro N
    induction N with
    | zero =>
      intro k
      rcases k with _ | k
      · simp [damped, live]
      · have h1 : Real.exp (-w (k + 1)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := h.w_nonneg (k + 1); linarith
        have h2 := h.defect (k + 1)
        have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        simp only [damped, live, surv, Function.iterate_zero, id, mul_one]
        refine h1.trans ?_
        rw [mul_one_div, ← add_div, le_div_iff₀ hk]
        linarith
    | succ N ih =>
      intro k
      have h1 : damped w (N + 1) k ≤ dampStep w (fun k => G k * surv N k / k) k +
          Real.exp (-w k) * (C₀ * killStep (killStep^[N] (fun i => 1 / (i : ℝ))) k) := by
        have h2 := killStep_mono ih k
        rw [killStep_add, killStep_mul] at h2
        calc _ ≤ Real.exp (-w k) * _ := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
          _ = _ := by rw [mul_add]; rfl
      refine h1.trans (add_le_add (h.super N k) ?_)
      rw [Function.iterate_succ_apply']
      have h3 : Real.exp (-w k) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := h.w_nonneg k; linarith
      have h4 : 0 ≤ C₀ * killStep (killStep^[N] (fun i => 1 / (i : ℝ))) k := by
        refine mul_nonneg h.C_nonneg ?_
        have := killStep_iterate_nonneg (f := fun i : ℕ => 1 / (i : ℝ)) (fun i => by positivity)
          (N + 1) k
        rwa [Function.iterate_succ_apply'] at this
      exact mul_le_of_le_one_left h4 h3
  have h1 := killStep_inv_le N k
  have h2 : G k * surv N k / k ≤ G k * stay N := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h.zero]
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_iff₀ hk0]
      calc _ ≤ G k * (k * stay N) := mul_le_mul_of_nonneg_left (surv_le N k) (h.nonneg k)
        _ = _ := by ring
  calc _ ≤ _ := key N k
    _ ≤ G k * stay N + C₀ * (5 * (k * (stay N / √((N : ℝ) + 1)))) :=
        add_le_add h2 (mul_le_mul_of_nonneg_left h1 h.C_nonneg)
    _ = _ := by ring

theorem le_damped (N k : ℕ) :
    stay N * (G k - (k : ℝ) ^ 3 / (N + 1) - (40 + 280 * C₀) *
      (∑' i : ℕ, (i : ℝ) * ((Real.exp (w i) - 1) * i)) * k / √((N : ℝ) + 1)) ≤ damped w N k := by
  set F := ∑' i : ℕ, (i : ℝ) * ((Real.exp (w i) - 1) * i) with hF
  have hD : ∀ i, 0 ≤ Real.exp (w i) - 1 := fun i => by
    have := Real.one_le_exp (h.w_nonneg i); linarith
  have hDG : ∀ i, 0 ≤ (Real.exp (w i) - 1) * G i := fun i => mul_nonneg (hD i) (h.nonneg i)
  have hDi : ∀ i : ℕ, 0 ≤ (Real.exp (w i) - 1) * (i : ℝ) := fun i =>
    mul_nonneg (hD i) (Nat.cast_nonneg i)
  have hle : ∀ i : ℕ, (i : ℝ) * ((Real.exp (w i) - 1) * G i) ≤ i * ((Real.exp (w i) - 1) * i) :=
    fun i => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.le i) (hD i))
      (Nat.cast_nonneg i)
  have hsG : Summable fun i : ℕ => (i : ℝ) * ((Real.exp (w i) - 1) * G i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (Nat.cast_nonneg i) (hDG i)) hle h.summ
  have hFG : ∑' i : ℕ, (i : ℝ) * ((Real.exp (w i) - 1) * G i) ≤ F := hsG.tsum_le_tsum hle h.summ
  have hF0 : 0 ≤ F := tsum_nonneg fun i => mul_nonneg (Nat.cast_nonneg i) (hDi i)
  have hq := stay_nonneg N
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  -- the potential of `(exp w - 1) G` is at most `k - G k`
  have hpot : ∑ m ∈ Finset.range (N + 1), killStep^[m] (fun i => (Real.exp (w i) - 1) * G i) k ≤
      k - G k := by
    refine potential_le (g := fun k => (k : ℝ) - G k) (fun k => ?_)
      (fun k => sub_nonneg.2 (h.le k)) (N + 1) k
    have e1 : killStep (fun k => (k : ℝ) - G k) k = (k : ℝ) - killStep G k := by
      have := congrFun (killStep_add (fun k => (k : ℝ)) (fun k => (-1) * G k)) k
      rw [killStep_mul, killStep_id] at this
      simp only [neg_mul, one_mul, ← sub_eq_add_neg] at this
      exact this
    have e2 : killStep G k = Real.exp (w k) * G k := by
      rw [h.eqn k, dampStep, ← mul_assoc, ← Real.exp_add]; simp
    rw [e1, e2]; ring
  have h1 := conv_potential_le hDG (by simp [h.zero]) hsG N k hpot
  have h2 : ∑ m ∈ Finset.range (N + 1),
      killStep^[m] (fun i => (Real.exp (w i) - 1) * damped w (N - m) i) k ≤
      ∑ m ∈ Finset.range (N + 1), (stay (N - m) *
        killStep^[m] (fun i => (Real.exp (w i) - 1) * G i) k +
        10 * C₀ * F * k * (stay (N - m) / √((N - m : ℕ) + 1 : ℝ) * wt m)) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have h3 : ∀ i, (Real.exp (w i) - 1) * damped w (N - m) i ≤
        stay (N - m) * ((Real.exp (w i) - 1) * G i) +
          5 * C₀ * (stay (N - m) / √((N - m : ℕ) + 1 : ℝ)) * ((Real.exp (w i) - 1) * i) := by
      intro i
      refine (mul_le_mul_of_nonneg_left (h.damped_le (N - m) i) (hD i)).trans (le_of_eq ?_)
      ring
    refine (killStep_iterate_mono h3 m k).trans ?_
    rw [killStep_iterate_add, killStep_iterate_mul, killStep_iterate_mul]
    have h4 := killStep_iterate_le hDi (by simp) h.summ m k
    have h5 : 0 ≤ 5 * C₀ * (stay (N - m) / √((N - m : ℕ) + 1 : ℝ)) := by
      have := h.C_nonneg; have := stay_nonneg (N - m); positivity
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    simp only
    refine add_le_add le_rfl (h6.trans (le_of_eq ?_))
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 := conv_small_le N
  have h4 : 0 ≤ 10 * C₀ * F * k := by have := h.C_nonneg; positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 := damped_duhamel w N k
  have h7 := le_surv N k
  have h8 : stay N * (k - G k + 40 * (∑' i : ℕ, (i : ℝ) * ((Real.exp (w i) - 1) * G i)) * k /
      √((N : ℝ) + 1)) ≤ stay N * (k - G k + 40 * F * k / √((N : ℝ) + 1)) := by gcongr
  have e : stay N * (G k - (k : ℝ) ^ 3 / (N + 1) - (40 + 280 * C₀) * F * k / √((N : ℝ) + 1)) =
      stay N * (k - (k : ℝ) ^ 3 / (N + 1)) - stay N * (k - G k + 40 * F * k / √((N : ℝ) + 1)) -
        10 * C₀ * F * k * (28 * (stay N / √((N : ℝ) + 1))) := by ring
  rw [e]
  linarith

/-- `damped w N k / stay N` differs from `G k` by at most a constant times `k^3 / √(N+1)`. -/
theorem damped_approx : ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ,
    |damped w N k / stay N - G k| ≤ C * (k : ℝ) ^ 3 / √((N : ℝ) + 1) := by
  set F := ∑' i : ℕ, (i : ℝ) * ((Real.exp (w i) - 1) * i) with hF
  have hF0 : 0 ≤ F := tsum_nonneg fun i => mul_nonneg (Nat.cast_nonneg i)
    (mul_nonneg (by have := Real.one_le_exp (h.w_nonneg i); linarith) (Nat.cast_nonneg i))
  have hC := h.C_nonneg
  refine ⟨5 * C₀ + 1 + (40 + 280 * C₀) * F, by positivity, fun N k => ?_⟩
  have hq := stay_pos N
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) k
  have hs1 : √((N : ℝ) + 1) ≤ N + 1 := by
    rw [Real.sqrt_le_left hn.le]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have h1 := h.damped_le N k
  have h2 := h.le_damped N k
  rw [← hF] at h2
  have h3 : damped w N k / stay N ≤ G k + 5 * C₀ * k / √((N : ℝ) + 1) := by
    rw [div_le_iff₀ hq]; linarith
  have h4 : G k - (k : ℝ) ^ 3 / (N + 1) - (40 + 280 * C₀) * F * k / √((N : ℝ) + 1) ≤
      damped w N k / stay N := by
    rw [le_div_iff₀ hq]; linarith
  have h5 : 5 * C₀ * k / √((N : ℝ) + 1) ≤ 5 * C₀ * ((k : ℝ) ^ 3 / √((N : ℝ) + 1)) := by
    rw [mul_div_assoc]; gcongr
  have h6 : (40 + 280 * C₀) * F * k / √((N : ℝ) + 1) ≤
      (40 + 280 * C₀) * F * ((k : ℝ) ^ 3 / √((N : ℝ) + 1)) := by rw [mul_div_assoc]; gcongr
  have h7 : (k : ℝ) ^ 3 / (N + 1) ≤ (k : ℝ) ^ 3 / √((N : ℝ) + 1) := by gcongr
  have h8 : 0 ≤ (k : ℝ) ^ 3 / √((N : ℝ) + 1) := by positivity
  have h9 : 0 ≤ 5 * C₀ * ((k : ℝ) ^ 3 / √((N : ℝ) + 1)) := by positivity
  have h10 : 0 ≤ (40 + 280 * C₀) * F * ((k : ℝ) ^ 3 / √((N : ℝ) + 1)) := by positivity
  rw [mul_div_assoc, abs_le]
  constructor <;> nlinarith

end Stationary

/-! ### The first moment -/

/-- The expectation of `∑_{t=0}^{N} v (X_t)` on survival, for the walk started at `k`. -/
noncomputable def moment (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => v k * live k
  | N + 1 => fun k => v k * surv (N + 1) k + killStep (moment v N) k

theorem moment_eq_sum (v : ℕ → ℝ) (N k : ℕ) : moment v N k =
    ∑ m ∈ Finset.range (N + 1), killStep^[m] (fun i => v i * surv (N - m) i) k := by
  induction N generalizing k with
  | zero => simp [moment, surv]
  | succ N ih =>
    have e : moment v N = fun k => ∑ m ∈ Finset.range (N + 1),
        killStep^[m] (fun i => v i * surv (N - m) i) k := funext ih
    rw [moment, e]
    beta_reduce
    rw [killStep_sum, Finset.sum_range_succ' _ (N + 1)]
    simp only [Nat.sub_zero, Function.iterate_zero, id, Nat.add_sub_add_right,
      Function.iterate_succ_apply']
    ring

theorem moment_le {v g : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k)
    (hs : Summable fun i : ℕ => (i : ℝ) * (v i * i))
    (hg : ∀ k, killStep g k + v k * k = g k) (hg0 : ∀ k, 0 ≤ g k) (N k : ℕ) :
    moment v N k ≤ stay N * (g k + 40 * (∑' i : ℕ, (i : ℝ) * (v i * i)) * k / √((N : ℝ) + 1)) := by
  rw [moment_eq_sum]
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    (conv_potential_le (f := fun i => v i * i)
      (fun k => mul_nonneg (hv k) (Nat.cast_nonneg k)) (by simp) hs N k
      (potential_le hg hg0 (N + 1) k))
  have h1 : ∀ i, v i * surv (N - m) i ≤ stay (N - m) * (v i * i) := fun i => by
    have := mul_le_mul_of_nonneg_left (surv_le (N - m) i) (hv i)
    linarith
  refine (killStep_iterate_mono h1 m k).trans ?_
  rw [killStep_iterate_mul]

end LumpSumPeriodicCorrectionNeverConstant
