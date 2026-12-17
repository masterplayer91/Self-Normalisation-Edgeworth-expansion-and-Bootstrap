import SelfNormalized.Section824RunTruncate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.Specification (liftGap liftIndices)
variable {d : ℕ} {ρ b : ℝ}

/-- Enumerate the manuscript's nonconstant monomials with no duplication.
The finite type is useful for applying the sample Gram estimates. -/
abbrev liftDim (p d : ℕ) := (liftIndices p d).card
abbrev multiIndex (p d : ℕ) := Fin p → Fin (d+1)

def exponentAt (p d : ℕ) (i : Fin (liftDim p d)) : multiIndex p d :=
  ((liftIndices p d).equivFin.symm i).1

def rawFeature (p d : ℕ) (i : Fin (liftDim p d)) (x : Fin p → ℝ) : ℝ :=
  ∏ j, (x j) ^ (exponentAt p d i j : ℕ)

theorem rawFeature_meas (p d : ℕ) (i : Fin (liftDim p d)) :
    Measurable (rawFeature p d i) := by
  unfold rawFeature
  fun_prop

theorem sum_lift (g : multiIndex p d → ℝ) :
    (∑ e ∈ liftIndices p d, g e) =
      ∑ i : Fin (liftDim p d), g (exponentAt p d i) := by
  let J := liftIndices p d
  rw [← Finset.sum_attach]
  exact ((J.equivFin.symm).sum_comp (fun e => g e.1)).symm

/-- The original lift gap gives the full Euclidean coefficient-space
gap for the enumerated feature vector, including quadratic coordinates. -/
theorem rawFeature_gap (P : RowLaw p) (gap : liftGap P d b ρ) :
    featureGap (P : Measure (Fin p → ℝ)) (rawFeature p d) b ρ := by
  classical
  intro t ht
  let J := liftIndices p d
  let a := fun e : multiIndex p d => if h : e ∈ J then t (J.equivFin ⟨e,h⟩) else 0
  have eval (i) : a (exponentAt p d i) = t i := by
    unfold a
    have h : exponentAt p d i ∈ J := (J.equivFin.symm i).2
    rw [dif_pos h]
    exact congrArg t (J.equivFin.apply_symm_apply i)
  have big : b^2 ≤ ∑ e ∈ liftIndices p d, a e ^ 2 := by
    rw [sum_lift]
    simp_rw [eval]
    exact ht
  have far := gap a big
  simp_rw [sum_lift,eval] at far
  unfold phi rawFeature
  simpa only [mul_comm Complex.I] using far

theorem raw_height_meas (p : ℕ) [NeZero p] :
    Measurable (rawSize : (Fin p → ℝ) → ℝ) := by
  have g := Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
    (f:=fun i (x : Fin p → ℝ) => |x i|) (fun i _ => (measurable_pi_apply i).abs)
  convert g using 1
  funext x
  exact (Finset.sup'_apply Finset.univ_nonempty (fun i (y : Fin p → ℝ) => |y i|) x).symm

end SelfNormalized.TwoRunBounds
end
