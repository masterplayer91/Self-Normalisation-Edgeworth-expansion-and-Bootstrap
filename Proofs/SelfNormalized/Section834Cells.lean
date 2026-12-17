import SelfNormalized.Section832Law
import SelfNormalized.Section834Window
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

open OrdinaryWildThreeHalves.AdaptiveSieve

def allBelow (X : α → Finset (Fin p)) := {w | X w = ∅}

def observed (x : Rows n p) (s : ℝ)
    (N : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) :=
  univ.filter fun j => s < component (draw x w) j + N w

variable [NeZero p]

theorem all_observed (x : Rows n p) (s : ℝ)
    (N : (Fin n → ℝ) → ℝ) :
    allBelow (observed x s N) = {w | maximum .upper (draw x w) + N w ≤ s} := by
  ext w
  change (univ.filter fun j => s < component (draw x w) j + N w) = ∅ ↔
    maximum .upper (draw x w) + N w ≤ s
  rw [←le_sub_iff_add_le]
  simp only [filter_eq_empty_iff,mem_univ,forall_const,not_lt,maximum,Finset.sup'_le_iff,
    coordScore,←le_sub_iff_add_le]

/-- Local intersection inputs up to an order depending on the dimension.
Every rejected coordinate has a separate cost. No Fourier bound at a
failed cell is requested. -/
structure Cells (μ : Measure α) (X : α → Finset (Fin p)) (v e : ℝ) where
  S : Finset (Fin p)
  m : ℕ
  order : 1 ≤ m
  mass : Finset (Fin p) → ℝ
  pos : ∀ J, 0 ≤ mass J
  a : ℝ
  an : 0 ≤ a
  u : ℕ → ℝ
  um : Monotone u
  un : ∀ k, 0 ≤ u k
  d : Fin p → ℝ
  dn : ∀ j, 0 ≤ d j
  retained : ∀ j ∈ S, u 1*d j ≤ 1
  approx : Finset (Fin p) → ℝ
  xm : ∀ J, MeasurableSet (X ⁻¹' {J})
  major : ∀ J ⊆ S, |approx J| ≤ cover mass a J
  test : ∀ J ⊆ S, J.card ≤ m → admissible u d J →
    |μ.real {w | J ⊆ X w} - approx J| ≤ toll u d (cover mass a) J
  loss : Fin p → ℝ
  deleted : ∀ j ∈ Sᶜ, μ.real {w | j ∈ X w} ≤ loss j
  total : (∑ j ∈ Sᶜ, loss j) + ((1/2:ℝ)^m * generating mass (2*a) +
      8 * ∑ j, coeff u (cover mass a) j * d j) + |partialSum approx S m - v| ≤ e

omit [NeZero p] in
theorem Cells.bound [IsProbabilityMeasure μ] {X : α → Finset (Fin p)} {v e : ℝ}
    (c : Cells μ X v e) : |μ.real (allBelow X) - v| ≤ e := by
  let T := {w | (c.S ∩ X w).card = 0}
  have a : allBelow X ⊆ T := by
    intro w h
    change X w = ∅ at h
    change (c.S ∩ X w).card = 0
    simp [h]
  have b : T ⊆ (allBelow X ∪ (⋃ j ∈ c.Sᶜ, {w | j ∈ X w})) := by
    intro w h
    by_cases j : X w = ∅
    · exact Or.inl j
    obtain ⟨i,ii⟩ := nonempty_iff_ne_empty.mpr j
    have k : i ∈ c.Sᶜ := mem_compl.mpr fun ic =>
      (nonempty_iff_ne_empty.mp ⟨i,mem_inter.mpr ⟨ic,ii⟩⟩) (card_eq_zero.mp h)
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,ii⟩⟩)
  have d : μ.real T ≤ μ.real (allBelow X) + ∑ j ∈ c.Sᶜ, c.loss j := by
    refine (measureReal_mono b).trans ((measureReal_union_le ..).trans (add_le_add le_rfl ?_))
    exact (measureReal_biUnion_finset_le (μ:=μ) c.Sᶜ (fun j => {w | j ∈ X w})).trans (sum_le_sum c.deleted)
  have l : |μ.real (allBelow X)-μ.real T| ≤ ∑ j ∈ c.Sᶜ, c.loss j := by
    rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono a))]
    linarith only [d]
  have o := law_bound μ X c.xm c.um c.un c.dn c.pos c.an c.major
    (fun J js sz bad => False.elim (bad (by
      intro i ii
      rw [sz]
      exact c.retained i (js ii)))) c.m c.order c.test
  refine (abs_sub_le _ (partialSum c.approx c.S c.m) _).trans ?_
  exact (add_le_add ((abs_sub_le _ (μ.real T) _).trans (add_le_add l o)) le_rfl).trans c.total
#print axioms Cells.bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
