/-
  The per-column energy event (moderate Gram event at a fixed clamp level `τ`): every column's
  clamped first and second averages are `δ`-close to their means. Off an event of probability
  `4 p exp(−n δ² / (8 max(τ², τ⁴)))`-type, every column energy is at least `n(1 − M/τ² − δ − (M/τ³ + δ)²)`.
-/
import SelfNormalized.Section814Hoeffding

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The energy event. -/
def energyEvent {n p : ℕ} (P : ProbabilityMeasure (Vec p)) (τ δ : ℝ) : Set (Rows n p) :=
  {x | ∀ j, |(∑ i, clampT τ (x i j) ^ 2) / n - ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p))| ≤ δ ∧
    |(∑ i, clampT τ (x i j)) / n - ∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| ≤ δ}

theorem energy_on_event {n p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K : ℝ}
    (data : dataClass P M κ K) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (x : Rows n p)
    (hx : x ∈ energyEvent P τ δ) (j : Fin p) :
    (n : ℝ) * (1 - M / τ ^ 2 - δ - (M / τ ^ 3 + δ) ^ 2) ≤ ∑ i, dev x i j ^ 2 :=
  dev_energy_gate P data x j hτ hδ (by unfold blockAverage; simpa using (hx j).1)
    (by unfold blockAverage; simpa using (hx j).2)

theorem energy_event_compl_le {n p : ℕ} (P : ProbabilityMeasure (Vec p)) (hn : 0 < n)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) :
    (sample P n).real (energyEvent P τ δ)ᶜ ≤
      p * (2 * Real.exp (-(n * δ ^ 2 / (2 * (2 * τ ^ 2) ^ 2))) +
        2 * Real.exp (-(n * δ ^ 2 / (2 * (2 * τ) ^ 2)))) := by
  have hsub : (energyEvent (n := n) P τ δ)ᶜ ⊆ ⋃ j : Fin p,
      ({x : Rows n p | δ < |(∑ i, clampT τ (x i j) ^ 2) / n -
          ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p))|} ∪
        {x : Rows n p | δ < |(∑ i, clampT τ (x i j)) / n -
          ∫ y, clampT τ (y j) ∂(P : Measure (Vec p))|}) := by
    intro x hx
    simp only [energyEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
    refine ⟨j, ?_⟩
    by_contra h
    push_neg at h
    exact hj ⟨h.1, h.2⟩
  have hcb : ∀ y : Vec p, ∀ j, |clampT τ (y j)| ≤ τ := fun y j => abs_clampT_le τ _ hτ.le
  have hE1 : ∀ j, |∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| ≤ τ := fun j => by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y, |clampT τ (y j)| ∂(P : Measure (Vec p)) ≤ ∫ _y, τ ∂(P : Measure (Vec p)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const τ) (Filter.Eventually.of_forall fun y => hcb y j)
      _ = τ := by simp
  have hsq : ∀ y : Vec p, ∀ j, clampT τ (y j) ^ 2 ≤ τ ^ 2 := fun y j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb y j) 2
  have hE2 : ∀ j, 0 ≤ ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p)) ∧
      ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p)) ≤ τ ^ 2 := fun j => by
    constructor
    · exact integral_nonneg fun _ => sq_nonneg _
    · calc ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p)) ≤ ∫ _y, τ ^ 2 ∂(P : Measure (Vec p)) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun y => hsq y j)
        _ = τ ^ 2 := by simp
  have hm : ∀ j, Measurable fun y : Vec p => clampT τ (y j) :=
    fun j => (clampT_measurable τ).comp (measurable_pi_apply j)
  calc (sample P n).real (energyEvent P τ δ)ᶜ
      ≤ (sample P n).real (⋃ j : Fin p, _) := measureReal_mono hsub
    _ ≤ ∑ j : Fin p, (sample P n).real (_ ∪ _) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin p, (2 * Real.exp (-(n * δ ^ 2 / (2 * (2 * τ ^ 2) ^ 2))) +
          2 * Real.exp (-(n * δ ^ 2 / (2 * (2 * τ) ^ 2)))) := by
        refine sum_le_sum fun j _ => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · refine hoeffding_avg P hn ((hm j).pow_const 2) (by positivity) (fun y => ?_) hδ
          have := hsq y j; have := (hE2 j).1; have := (hE2 j).2
          have := sq_nonneg (clampT τ (y j))
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg τ]
        · refine hoeffding_avg P hn (hm j) (by positivity) (fun y => ?_) hδ
          have h1 := hcb y j; have h2 := hE1 j
          calc _ ≤ |clampT τ (y j)| + |∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| := abs_sub _ _
            _ ≤ 2 * τ := by linarith
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Section811
end OrdinaryWildThreeHalves
