/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LumpSumPeriodicCorrectionNeverConstant.Defs
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The chain `Y` from a general start

`chainFrom i ω` is the chain of `Defs.lean` started at `i`. The first driving point is independent of
the later ones, and this gives the one-step formulas `lintegral_step` and `integral_step`. The law of
finite paths follows (`chain_path_law`).
-/

@[expose] public section

namespace LumpSumPeriodicCorrectionNeverConstant

open MeasureTheory
open scoped ENNReal

instance : IsProbabilityMeasure driveLaw := by unfold driveLaw; infer_instance

instance : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

/-- A uniform point of `[0, 1]` is at most `c` with probability `c`, for `0 ≤ c ≤ 1`. -/
theorem volume_le (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (volume : Measure unitInterval) {x | (x : ℝ) ≤ c} = ENNReal.ofReal c := by
  have : {x : unitInterval | (x : ℝ) ≤ c} = Set.Iic ⟨c, h0, h1⟩ := by
    ext x; exact Iff.rfl
  rw [this, unitInterval.volume_Iic]

theorem measurableSet_le_coe (c : ℝ) : MeasurableSet {x : unitInterval | (x : ℝ) ≤ c} :=
  measurable_subtype_coe measurableSet_Iic

/-- The state reached from `i` with the driving point `x`. -/
noncomputable def move (i : ℕ) (x : unitInterval) : ℕ :=
  if (x : ℝ) ≤ ((i : ℝ) + 2) / (2 * (i : ℝ) + 2) then i + 1 else i - 1

/-- The chain started at `i`. -/
noncomputable def chainFrom (i : ℕ) (ω : ℕ → unitInterval) : ℕ → ℕ
  | 0 => i
  | t + 1 => move (chainFrom i ω t) (ω t)

theorem chain_eq_chainFrom (ω : ℕ → unitInterval) (t : ℕ) : chain ω t = chainFrom 0 ω t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [chain, chainFrom, ih, move]

/-- The driving sequence without its first point. -/
def shift (ω : ℕ → unitInterval) : ℕ → unitInterval := fun t => ω (t + 1)

theorem chainFrom_succ (i : ℕ) (ω : ℕ → unitInterval) (t : ℕ) :
    chainFrom i ω (t + 1) = chainFrom (move i (ω 0)) (shift ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [chainFrom, ih]; rfl

theorem measurable_move (i : ℕ) : Measurable (move i) :=
  Measurable.ite (measurable_subtype_coe measurableSet_Iic) measurable_const measurable_const

theorem measurable_shift : Measurable shift :=
  measurable_pi_iff.2 fun t => measurable_pi_apply (t + 1)

theorem measurable_chainFrom (i t : ℕ) : Measurable fun ω => chainFrom i ω t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h : Measurable fun p : ℕ × unitInterval => move p.1 p.2 :=
      measurable_from_prod_countable_right fun i => measurable_move i
    exact h.comp (ih.prodMk (measurable_pi_apply t))

/-- Put a point in front of a driving sequence. -/
def consSeq (p : unitInterval × (ℕ → unitInterval)) : ℕ → unitInterval
  | 0 => p.1
  | t + 1 => p.2 t

theorem measurable_consSeq : Measurable consSeq := by
  refine measurable_pi_iff.2 fun t => ?_
  rcases t with _ | t
  · exact measurable_fst
  · exact (measurable_pi_apply t).comp measurable_snd

/-- The first driving point is uniform and independent of the later ones. -/
theorem measurePreserving_consSeq :
    MeasurePreserving consSeq ((volume : Measure unitInterval).prod driveLaw) driveLaw := by
  refine ⟨measurable_consSeq, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_consSeq (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set t' : ℕ → Set unitInterval := fun i => if i ∈ s then t i else Set.univ with ht'
  have hm : ∀ i, MeasurableSet (t' i) := fun i => by
    simp only [ht']; split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range (n + 1) :=
    ⟨s.sup id, fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  have e : consSeq ⁻¹' (Set.pi (s : Set ℕ) t) =
      t' 0 ×ˢ Set.pi ((Finset.range n : Finset ℕ) : Set ℕ) (fun i => t' (i + 1)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_range, ht']
    constructor
    · intro h
      constructor
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · intro i _
        split_ifs with h0
        · exact h (i + 1) h0
        · trivial
    · rintro ⟨h0, h1⟩ i hi
      rcases i with _ | i
      · rw [ite_eq_left hi] at h0; exact h0
      · have := h1 i (by have := Finset.mem_range.1 (hn hi); omega)
        rw [ite_eq_left hi] at this; exact this
  rw [e, Measure.prod_prod, driveLaw, Measure.infinitePi_pi _ fun i _ => hm (i + 1)]
  have e2 : ∏ i ∈ s, (volume : Measure unitInterval) (t i) =
      ∏ i ∈ Finset.range (n + 1), (volume : Measure unitInterval) (t' i) := by
    rw [← Finset.prod_subset hn]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [ht', ite_eq_left hi]
    · intro i _ hi
      simp only [ht', ite_eq_right hi, measure_univ]
  rw [e2, Finset.prod_range_succ']
  ring

/-- The probability of an up-step from `i`. -/
noncomputable def upP (i : ℕ) : ℝ := ((i : ℝ) + 2) / (2 * i + 2)

/-- The probability of a down-step from `i`. -/
noncomputable def downP (i : ℕ) : ℝ := (i : ℝ) / (2 * i + 2)

theorem upP_nonneg (i : ℕ) : 0 ≤ upP i := by unfold upP; positivity

theorem downP_nonneg (i : ℕ) : 0 ≤ downP i := by unfold downP; positivity

theorem upP_add_downP (i : ℕ) : upP i + downP i = 1 := by
  unfold upP downP; field_simp; ring

theorem volume_up (i : ℕ) : (volume : Measure unitInterval)
    {x | (x : ℝ) ≤ ((i : ℝ) + 2) / (2 * (i : ℝ) + 2)} = ENNReal.ofReal (upP i) := by
  have h0 := upP_nonneg i
  have h1 : upP i ≤ 1 := by have := upP_add_downP i; have := downP_nonneg i; linarith
  have : {x : unitInterval | (x : ℝ) ≤ ((i : ℝ) + 2) / (2 * (i : ℝ) + 2)} =
      Set.Iic ⟨upP i, h0, h1⟩ := by ext x; exact Iff.rfl
  rw [this, unitInterval.volume_Iic]

theorem measurableSet_up (i : ℕ) :
    MeasurableSet {x : unitInterval | (x : ℝ) ≤ ((i : ℝ) + 2) / (2 * (i : ℝ) + 2)} :=
  measurable_subtype_coe measurableSet_Iic

theorem volume_down (i : ℕ) : (volume : Measure unitInterval)
    {x | (x : ℝ) ≤ ((i : ℝ) + 2) / (2 * (i : ℝ) + 2)}ᶜ = ENNReal.ofReal (downP i) := by
  rw [prob_compl_eq_one_sub (measurableSet_up i), volume_up, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (upP_nonneg i)]
  congr 1
  have := upP_add_downP i
  linarith

theorem move_consSeq (i : ℕ) (p : unitInterval × (ℕ → unitInterval)) :
    move i (consSeq p 0) = move i p.1 ∧ shift (consSeq p) = p.2 := ⟨rfl, rfl⟩

/-- The one-step formula for expectations in `[0, ∞]`. -/
theorem lintegral_step (i : ℕ) (g : ℕ → (ℕ → unitInterval) → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    ∫⁻ ω, g (move i (ω 0)) (shift ω) ∂driveLaw =
      ENNReal.ofReal (upP i) * ∫⁻ ω, g (i + 1) ω ∂driveLaw +
        ENNReal.ofReal (downP i) * ∫⁻ ω, g (i - 1) ω ∂driveLaw := by
  have hm : Measurable fun p : ℕ × (ℕ → unitInterval) => g p.1 p.2 :=
    measurable_from_prod_countable_right hg
  have hF : Measurable fun ω => g (move i (ω 0)) (shift ω) :=
    hm.comp (((measurable_move i).comp (measurable_pi_apply 0)).prodMk measurable_shift)
  rw [← measurePreserving_consSeq.lintegral_comp hF,
    lintegral_prod (fun p => g (move i (consSeq p 0)) (shift (consSeq p)))
      (hF.comp measurable_consSeq).aemeasurable]
  change ∫⁻ x, ∫⁻ ω, g (move i x) ω ∂driveLaw = _
  rw [← lintegral_add_compl _ (measurableSet_up i)]
  congr 1
  · rw [setLIntegral_congr_fun (g := fun _ => ∫⁻ ω, g (i + 1) ω ∂driveLaw) (measurableSet_up i)
      (fun x hx => by simp only [move, ite_eq_left (show (x : ℝ) ≤ _ from hx)]),
      setLIntegral_const, volume_up, mul_comm]
  · rw [setLIntegral_congr_fun (g := fun _ => ∫⁻ ω, g (i - 1) ω ∂driveLaw) (measurableSet_up i).compl
      (fun x hx => by simp only [move, ite_eq_right (show ¬ (x : ℝ) ≤ _ from hx)]),
      setLIntegral_const, volume_down, mul_comm]

/-- The one-step formula for bounded real functions. -/
theorem integral_step (i : ℕ) (g : ℕ → (ℕ → unitInterval) → ℝ) (hg : ∀ j, Measurable (g j))
    {C : ℝ} (hC : ∀ j ω, ‖g j ω‖ ≤ C) :
    ∫ ω, g (move i (ω 0)) (shift ω) ∂driveLaw =
      upP i * ∫ ω, g (i + 1) ω ∂driveLaw + downP i * ∫ ω, g (i - 1) ω ∂driveLaw := by
  have hm : Measurable fun p : ℕ × (ℕ → unitInterval) => g p.1 p.2 :=
    measurable_from_prod_countable_right hg
  have hF : Measurable fun ω => g (move i (ω 0)) (shift ω) :=
    hm.comp (((measurable_move i).comp (measurable_pi_apply 0)).prodMk measurable_shift)
  have hF2 : Measurable fun p : unitInterval × (ℕ → unitInterval) => g (move i p.1) p.2 :=
    hF.comp measurable_consSeq
  have e : ∫ ω, g (move i (ω 0)) (shift ω) ∂driveLaw =
      ∫ p, g (move i p.1) p.2 ∂((volume : Measure unitInterval).prod driveLaw) := by
    conv_lhs => rw [← measurePreserving_consSeq.map_eq]
    rw [integral_map measurable_consSeq.aemeasurable hF.aestronglyMeasurable]
    rfl
  have hint : Integrable (fun p : unitInterval × (ℕ → unitInterval) => g (move i p.1) p.2)
      ((volume : Measure unitInterval).prod driveLaw) :=
    Integrable.of_bound hF2.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => hC _ _)
  rw [e, integral_prod _ hint, ← integral_add_compl (measurableSet_up i) hint.integral_prod_left]
  congr 1
  · rw [setIntegral_congr_fun (g := fun _ => ∫ ω, g (i + 1) ω ∂driveLaw) (measurableSet_up i)
      (fun x hx => by simp only [move, ite_eq_left (show (x : ℝ) ≤ _ from hx)]),
      setIntegral_const, Measure.real, volume_up, ENNReal.toReal_ofReal (upP_nonneg i), smul_eq_mul]
  · rw [setIntegral_congr_fun (g := fun _ => ∫ ω, g (i - 1) ω ∂driveLaw) (measurableSet_up i).compl
      (fun x hx => by simp only [move, ite_eq_right (show ¬ (x : ℝ) ≤ _ from hx)]),
      setIntegral_const, Measure.real, volume_down, ENNReal.toReal_ofReal (downP_nonneg i),
      smul_eq_mul]

/-- The one-step formula for probabilities. -/
theorem measure_step (i : ℕ) (A : ℕ → Set (ℕ → unitInterval)) (hA : ∀ j, MeasurableSet (A j)) :
    driveLaw {ω | shift ω ∈ A (move i (ω 0))} =
      ENNReal.ofReal (upP i) * driveLaw (A (i + 1)) +
        ENNReal.ofReal (downP i) * driveLaw (A (i - 1)) := by
  have h := lintegral_step i (fun j => (A j).indicator 1) fun j => measurable_one.indicator (hA j)
  have hm : MeasurableSet {ω : ℕ → unitInterval | shift ω ∈ A (move i (ω 0))} := by
    have h1 : MeasurableSet {p : ℕ × (ℕ → unitInterval) | p.2 ∈ A p.1} := by
      have : Measurable fun p : ℕ × (ℕ → unitInterval) => (A p.1).indicator
          (1 : (ℕ → unitInterval) → ℝ≥0∞) p.2 :=
        measurable_from_prod_countable_right fun j => measurable_one.indicator (hA j)
      convert this (measurableSet_singleton 1) using 1
      ext p
      by_cases hp : p.2 ∈ A p.1 <;> simp [hp]
    exact h1.preimage
      (((measurable_move i).comp (measurable_pi_apply 0)).prodMk measurable_shift)
  simp only [lintegral_indicator_one (hA _)] at h
  rw [← h, ← lintegral_indicator_one hm]
  rfl

/-! ### The law of finite paths -/

theorem stepProb_up (i : ℕ) : stepProb i (i + 1) = upP i := by simp [stepProb, upP]

theorem stepProb_nonneg (i j : ℕ) : 0 ≤ stepProb i j := by
  unfold stepProb; split_ifs <;> positivity

theorem chainFrom_path_law (n : ℕ) (y : ℕ → ℕ) :
    driveLaw {ω | ∀ t ≤ n, chainFrom (y 0) ω t = y t} =
      ENNReal.ofReal (∏ t ∈ Finset.range n, stepProb (y t) (y (t + 1))) := by
  induction n generalizing y with
  | zero => simp [chainFrom]
  | succ n ih =>
    set A : ℕ → Set (ℕ → unitInterval) := fun j =>
      {ω | j = y 1 ∧ ∀ t ≤ n, chainFrom (y 1) ω t = y (t + 1)} with hA
    have hAm : ∀ j, MeasurableSet (A j) := by
      intro j
      have e : A j = {_ω | j = y 1} ∩ ⋂ t ∈ Finset.range (n + 1),
          {ω | chainFrom (y 1) ω t = y (t + 1)} := by
        ext ω; simp [hA, Nat.lt_succ_iff]
      rw [e]
      exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun t _ =>
        measurable_chainFrom _ t (measurableSet_singleton _))
    have e : {ω : ℕ → unitInterval | ∀ t ≤ n + 1, chainFrom (y 0) ω t = y t} =
        {ω | shift ω ∈ A (move (y 0) (ω 0))} := by
      ext ω
      constructor
      · intro h
        have h1 : move (y 0) (ω 0) = y 1 := by
          have := h 1 (by omega)
          rwa [chainFrom_succ] at this
        refine ⟨h1, fun t ht => ?_⟩
        have := h (t + 1) (by omega)
        rwa [chainFrom_succ, h1] at this
      · rintro ⟨h1, h2⟩ t ht
        rcases t with _ | t
        · rfl
        · rw [chainFrom_succ, h1]; exact h2 t (by omega)
    rw [e, measure_step _ A hAm, Finset.prod_range_succ',
      mul_comm (∏ t ∈ Finset.range n, stepProb (y (t + 1)) (y (t + 1 + 1))),
      ENNReal.ofReal_mul (stepProb_nonneg _ _), ← ih (fun t => y (t + 1))]
    simp only [zero_add]
    have hB : ∀ j, j = y 1 → A j = {ω | ∀ t ≤ n, chainFrom (y 1) ω t = y (t + 1)} := by
      intro j hj; ext ω; simp [hA, hj]
    have hE : ∀ j, j ≠ y 1 → A j = ∅ := by intro j hj; ext ω; simp [hA, hj]
    by_cases h1 : y 1 = y 0 + 1
    · have h2 : y 0 - 1 ≠ y 1 := by omega
      rw [hB _ h1.symm, hE _ h2, h1, stepProb_up]
      simp [mul_comm]
    · rw [hE _ (Ne.symm h1)]
      by_cases h2 : y 1 + 1 = y 0
      · have h3 : y 0 - 1 = y 1 := by omega
        have h4 : stepProb (y 0) (y 1) = downP (y 0) := by simp [stepProb, h1, h2, downP]
        rw [hB _ h3, h4]
        simp
      · have h4 : stepProb (y 0) (y 1) = 0 := by simp [stepProb, h1, h2]
        rw [h4]
        rcases Nat.eq_zero_or_pos (y 0) with h0 | h0
        · simp [downP, h0]
        · rw [hE _ (by omega)]; simp

/-- Under `driveLaw` the process `chain` is the Markov chain started at `0` with transition
probabilities `stepProb`: every finite path `y 0 = 0, y 1, …, y n` has the product of its transition
probabilities as its probability. -/
theorem chain_path_law (n : ℕ) (y : ℕ → ℕ) (hy : y 0 = 0) :
    driveLaw {ω | ∀ t ≤ n, chain ω t = y t} =
      ENNReal.ofReal (∏ t ∈ Finset.range n, stepProb (y t) (y (t + 1))) := by
  rw [← chainFrom_path_law, hy]
  simp only [chain_eq_chainFrom]

end LumpSumPeriodicCorrectionNeverConstant
