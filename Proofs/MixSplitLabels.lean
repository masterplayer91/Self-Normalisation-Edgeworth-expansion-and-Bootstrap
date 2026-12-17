import MixSplitInject
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {n m i : ℕ}
open scoped Classical

def labels (L : ℝ) (x : Rows n p) := univ.filter (fun j : Fin n => x j ∉ discard L)

def cellSet (L : ℝ) (T : Finset (Fin n)) (j : Fin n) : Set (Vec p) :=
  if j ∈ T then (discard L)ᶜ else discard L

def cell (L : ℝ) (T : Finset (Fin n)) : Set (Rows n p) :=
  Set.univ.pi (cellSet L T)

theorem cell_meas (p : ℕ) (L : ℝ) (T : Finset (Fin n)) :
    MeasurableSet (cell (p:=p) L T) := by
  apply MeasurableSet.univ_pi; intro j
  unfold cellSet; split
  · exact (discard_meas p L).compl
  · exact discard_meas p L

theorem mem_cell (L : ℝ) (x : Rows n p) (T : Finset (Fin n)) :
    x ∈ cell L T ↔ labels L x = T := by
  rw [cell, Set.mem_univ_pi]
  constructor
  · intro h
    ext j
    simp only [labels, mem_filter,mem_univ,true_and]
    specialize h j
    by_cases hj : j ∈ T <;> simp [cellSet,hj] at h ⊢ <;> assumption
  · rintro rfl j
    by_cases h : x j ∈ discard L <;> simp [cellSet,labels,h]

def active (i : ℕ) (T : Finset (Fin n)) := T.filter (fun j => j.val < i)

def pick (i m : ℕ) (T : Finset (Fin n)) : Finset (Fin n) :=
  if h : m ≤ (active i T).card then (exists_subset_card_eq h).choose else ∅

theorem pick_ok {T : Finset (Fin n)} (h : m ≤ (active i T).card) :
    pick i m T ⊆ active i T ∧ (pick i m T).card = m := by
  rw [pick,dif_pos h]
  exact (exists_subset_card_eq h).choose_spec

def offset (P : RowLaw p) (L : ℝ) (i m : ℕ) {n : ℕ} (x : Rows n p) : State p :=
  ∑ j : Fin n, if j.val < i then
    if j ∈ pick i m (labels L x) then offsetPart P L n else dataStep n (x j) else 0

theorem offset_meas (P : RowLaw p) (L : ℝ) (i m n : ℕ) : Measurable (offset (n:=n) P L i m) := by
  apply Finset.measurable_sum; intro j _
  by_cases h : j.val < i
  · simp only [h,if_true]
    have ev : MeasurableSet {x : Rows n p | j ∈ pick i m (labels L x)} := by
      let W := (univ : Finset (Finset (Fin n))).filter (fun T => j ∈ pick i m T)
      have e : {x : Rows n p | j ∈ pick i m (labels L x)} = ⋃ T ∈ W, cell L T := by
        ext x
        simp [W,mem_cell]
      rw [e]
      exact MeasurableSet.biUnion W.countable_toSet (fun T _ => cell_meas p L T)
    exact measurable_const.ite ev ((data_meas n).comp (measurable_pi_apply j))
  simp only [h,if_false,not_false_eq_true]
  exact measurable_const

theorem active_count (L : ℝ) (x : Rows n p) (hi : i ≤ n) :
    ((active i (labels L x)).card : ℝ) = (i:ℝ) - badCount L i x := by
  let I := univ.filter (fun j : Fin n => j.val < i)
  have c : I.card = i := by
    rcases lt_or_eq_of_le hi with h|rfl
    · have e : I = Iio (⟨i,h⟩ : Fin n) := by ext; simp [I,Fin.lt_def]
      rw [e,Fin.card_Iio]
    have e : I = univ := by ext j; simp [I,j.isLt]
    rw [e,card_univ,Fintype.card_fin]
  have e : active i (labels L x) = I.filter (fun j => x j ∉ discard L) := by
    ext j; simp [active,labels,I,and_comm]
  rw [e,badCount,← sum_filter]
  have diff : (∑ j ∈ I, (discard L).indicator (fun _ => (1:ℝ)) (x j)) =
      ∑ j ∈ I, (1 - if x j ∉ discard L then (1:ℝ) else 0) := by
    apply sum_congr rfl; intro j _
    by_cases h : x j ∈ discard L <;> simp [h]
  rw [diff,sum_sub_distrib,← sum_filter,sum_const,sum_const,c]
  simp

end SelfNormalized.FixedEndpoint.Mixed
