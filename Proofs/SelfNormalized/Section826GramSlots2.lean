import SelfNormalized.Section826GramSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

/-- Every quadratic slot corresponds to a pair of coordinates. Removing one
unit of multiplicity leaves a unique unit vector, also for a square. -/
theorem quadraticSlot_surj (p : ℕ) (u : degreeSlots p 2) :
    ∃ i j : Fin p, quadraticSlot i j = u := by
  let e := exponentAt p 4 u.1
  have sum : ∑ k, (e k : ℕ) = 2 := (Finset.mem_filter.mp u.2).2
  obtain ⟨i,hi⟩ : ∃ i, (e i : ℕ) ≠ 0 := by
    by_contra! h
    simp [h] at sum
  let f := fun k => (e k : ℕ) - (if k=i then 1 else 0)
  have split (k) : (e k : ℕ) = (if k=i then 1 else 0) + f k := by
    by_cases h : k = i
    · subst k
      simp [f]
      omega
    simp [f,h]
  have sf : ∑ k, f k = 1 := by
    have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => split k)
    rw [sum, Finset.sum_add_distrib] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    omega
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sf.trans_ne one_ne_zero)
  have fj : f j = 1 := by
    have g := Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have unit (k) : f k = if k=j then 1 else 0 := by
    by_cases h : k=j
    · simpa [h] using fj
    have q := Finset.sum_le_sum_of_subset (f:=f)
      (Finset.subset_univ ({k,j} : Finset (Fin p)))
    rw [Finset.sum_pair h, sf, fj] at q
    rw [if_neg h]
    omega
  refine ⟨i,j,Subtype.ext ?_⟩
  apply (liftIndices p 4).equivFin.symm.injective
  apply Subtype.ext
  change exponentAt p 4 (quadraticSlot i j).val = e
  unfold quadraticSlot monomialSlot exponentAt
  simp only [Equiv.symm_apply_apply]
  funext k
  apply Fin.ext
  exact ((split k).trans (congrArg (fun a => (if k=i then 1 else 0) + a) (unit k))).symm

theorem quadraticSlot_lt_iff_norm (v : degreeSlots p 2 → ℝ) {d : ℝ} (dp : 0 < d) :
    (∀ j k, |v (quadraticSlot j k)| < d) ↔ ‖v‖ < d := by
  rw [pi_norm_lt_iff dp]
  simp only [Real.norm_eq_abs]
  constructor
  · intro h u
    obtain ⟨i,j,rfl⟩ := quadraticSlot_surj p u
    exact h i j
  exact fun h i j => h (quadraticSlot i j)

theorem quadraticSlot_le_iff_norm (v : degreeSlots p 2 → ℝ) {d : ℝ} (dn : 0 ≤ d) :
    (∀ j k, |v (quadraticSlot j k)| ≤ d) ↔ ‖v‖ ≤ d := by
  rw [pi_norm_le_iff_of_nonneg dn]
  simp only [Real.norm_eq_abs]
  constructor
  · intro h u
    obtain ⟨i,j,rfl⟩ := quadraticSlot_surj p u
    exact h i j
  exact fun h i j => h (quadraticSlot i j)

theorem scatterBad_iff_norm [NeZero n] [NeZero p] (x : Rows n p) (w : Fin n → ℝ)
    {d : ℝ} (dp : 0 < d) :
    w ∈ scatterBad x d ↔ d ≤ ‖(observedPlane x w).2‖ := by
  rw [scatterBad_iff_plane, ← not_lt, ← quadraticSlot_lt_iff_norm _ dp]
  simp only [not_forall, not_lt]

#print axioms quadraticSlot_surj
#print axioms scatterBad_iff_norm
end SelfNormalized.TwoRunBounds
end
