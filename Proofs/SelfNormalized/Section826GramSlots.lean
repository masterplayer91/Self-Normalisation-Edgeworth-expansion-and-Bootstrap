import SelfNormalized.Section825RunObserved
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

/-- Select a monomial by its exponent vector in the finite feature enumeration. -/
def monomialSlot {r : ℕ} (e : multiIndex p 4)
    (h : ∑ j, (e j : ℕ) = r) (hr : 1 ≤ r ∧ r ≤ 4) : degreeSlots p r := by
  have mem : e ∈ liftIndices p 4 := by
    simpa [liftIndices, h] using hr
  refine ⟨(liftIndices p 4).equivFin ⟨e,mem⟩, ?_⟩
  simpa [degreeSlots, exponentAt] using h

theorem raw_monomialSlot {r : ℕ} (e : multiIndex p 4)
    (h : ∑ j, (e j : ℕ) = r) (hr : 1 ≤ r ∧ r ≤ 4) (x : Fin p → ℝ) :
    rawFeature p 4 (monomialSlot e h hr) x = ∏ j, (x j)^(e j : ℕ) := by
  simp [rawFeature, monomialSlot, exponentAt]

def linearSlot (j : Fin p) : degreeSlots p 1 :=
  monomialSlot (p:=p) (fun i => ⟨if i = j then 1 else 0, by split <;> decide⟩) (by simp) (by decide)

def quadraticSlot (j k : Fin p) : degreeSlots p 2 :=
  monomialSlot (p:=p) (fun i => ⟨(if i = j then 1 else 0) + (if i = k then 1 else 0),
      by split_ifs <;> decide⟩)
    (by simp [Finset.sum_add_distrib]) (by decide)

private theorem pow_unit_slot (j i : Fin p) (x : Fin p → ℝ) :
    x i ^ (if i = j then 1 else 0 : ℕ) = (if i = j then x i else 1) := by
  split <;> simp

theorem raw_linearSlot (j : Fin p) (x : Fin p → ℝ) :
    rawFeature p 4 (linearSlot j) x = x j := by
  rw [linearSlot, raw_monomialSlot]
  simp [pow_unit_slot]

theorem raw_quadraticSlot (j k : Fin p) (x : Fin p → ℝ) :
    rawFeature p 4 (quadraticSlot j k) x = x j * x k := by
  rw [quadraticSlot, raw_monomialSlot]
  simp only [pow_add, Finset.prod_mul_distrib]
  simp [pow_unit_slot]

theorem quadraticSlot_symm (j k : Fin p) : quadraticSlot j k = quadraticSlot k j := by
  unfold quadraticSlot
  congr 1
  funext i
  exact Fin.ext (Nat.add_comm _ _)

def planeNumerator (z : RankPlane p) (j : Fin p) : ℝ := z.1 (linearSlot j)

def planeScatter (x : Rows n p) (z : RankPlane p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => scatterEntry (normalizedRows x) j k + z.2 (quadraticSlot j k)

theorem observed_numerator (x : Rows n p) (w : Fin n → ℝ) (j : Fin p) :
    planeNumerator (observedPlane x w) j = ∑ i, weighted (normalizedRows x) w i j := by
  simp only [planeNumerator, observedPlane, raw_linearSlot, weighted, normalizedRows,
    Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem observed_scatter (x : Rows n p) (w : Fin n → ℝ) (j k : Fin p) :
    planeScatter x (observedPlane x w) j k = scatterEntry (weighted (normalizedRows x) w) j k := by
  simp only [planeScatter, Matrix.of_apply, observedPlane, raw_quadraticSlot,
    scatterEntry, normalizedRows, weighted, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (n:ℝ) = √(n:ℝ)*√(n:ℝ) from (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm]
  simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
  ring

theorem scatterBad_iff_plane [NeZero n] [NeZero p] (x : Rows n p) (w : Fin n → ℝ) (d : ℝ) :
    w ∈ scatterBad x d ↔ ∃ j k, d ≤ |(observedPlane x w).2 (quadraticSlot j k)| := by
  simp only [scatterBad, Set.mem_setOf_eq, ← observed_scatter, planeScatter, Matrix.of_apply,
    add_sub_cancel_left]

#print axioms observed_scatter
end SelfNormalized.TwoRunBounds
end
