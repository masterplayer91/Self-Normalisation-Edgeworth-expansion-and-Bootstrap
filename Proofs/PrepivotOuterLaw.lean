import PrepivotQuarticWindows
import EmpiricalGaussianPrepivot

open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments EmpiricalCalibration EmpiricalTube EmpiricalTwoBands EmpiricalRankEvents
open OrdinaryCLT Specification FiniteEmpiricalQuantile

private theorem absolute_rescale {n p : ℕ} [NeZero p] (d : Vec p)
    (nd : ∀j,d j≠0) (x : Rows n p) : maximum .absolute (reunit d x) = maximum .absolute x := by
  have cn j : columnNorm (reunit d x) j = |d j| * columnNorm x j := by
    simp only [columnNorm,reunit,units,mul_pow,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have eq j : component (reunit d x) j = (d j/|d j|) * component x j := by
    simp only [component,cn,reunit,units,←Finset.mul_sum]
    ring
  unfold maximum
  congr 1
  funext j
  simp [coordScore,eq,abs_mul,abs_div,abs_ne_zero.mpr (nd j)]

theorem inclusive_rank_rescale {n p : ℕ} [NeZero n] [NeZero p] (d : Vec p)
    (nd : ∀j,d j≠0) (x : Rows n p) : empiricalRank (reunit d x) = empiricalRank x := by
  have pick (i : Fin n → Fin n) : selected (reunit d x) i = reunit d (selected x i) := by
    ext k j
    simp only [reunit,units,selected,centered,←Finset.mul_sum]
    ring
  apply mass_congr
  intro i
  change maximum .absolute (selected (reunit d x) i) ≤ maximum .absolute (reunit d x) ↔ _
  simp only [pick,absolute_rescale d nd]
  rfl

/-- Exact conditional distribution of the actual outer rank, after changing
units. Applying this to a singleton, an open half-line or a closed half-line
retains all ties, even when the parent has only one distinct row. -/
theorem conditional_outer_rank_law {n p : ℕ} [NeZero n] [NeZero p]
    (x : Rows n p) (d : Vec p) (nd : ∀j,d j≠0) (B : Set ℝ) (mb : MeasurableSet B) :
    empirical x {y | empiricalRank y ∈ B} =
      (Measure.pi (fun _ : Fin n => (standardizedFitted x d : Measure (Vec p)))).real
        {y | empiricalRank y ∈ B} := by
  let ν := fitted x
  let Q := (standardizedFitted x d : Measure (Vec p))
  let E := {y : Rows n p | empiricalRank y ∈ B}
  have me : MeasurableSet E := inclusive_obs mb
  have mp : MeasurePreserving (reunit (n:=n) d)
      (Measure.pi (fun _ : Fin n => ν)) (Measure.pi (fun _ : Fin n => Q)) := by
    apply measurePreserving_pi
    intro j
    refine ⟨units_measurable d,?_⟩
    change ((indexLaw n).map (centered x)).map (units d) = (indexLaw n).map _
    rw [Measure.map_map (units_measurable d) (measurable_of_finite _)]
    rfl
  have pre : reunit d ⁻¹' E = E := by
    ext y
    change empiricalRank (reunit d y) ∈ B ↔ _
    rw [inclusive_rank_rescale d nd]
    rfl
  rw [fitted_exact x E me]
  change (Measure.pi (fun _ : Fin n=>ν)).real E = (Measure.pi (fun _ : Fin n=>Q)).real E
  calc
    _ = (Measure.pi (fun _ : Fin n => ν)).real ((reunit d) ⁻¹' E) := by rw [pre]
    _ = _ := congrArg ENNReal.toReal (mp.measure_preimage me.nullMeasurableSet)

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.conditional_outer_rank_law
