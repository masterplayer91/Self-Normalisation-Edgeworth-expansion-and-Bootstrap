import Wild45.Scalar
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

/-- A concrete witness for the ordinary multiplier hypothesis. The
piecewise uniform law is also the second law of the extrapolation. -/
theorem match2 : Match W₂ := by
  refine ⟨weight2.bounded,weight2.mean,weight2.square,weight2.cube,?_⟩
  intro E h
  have z (S : Set ℝ) : (volume.restrict S) E = 0 :=
    le_antisymm ((Measure.restrict_le_self E).trans h.le) bot_le
  change run2 E = 0
  simp only [run2,Measure.add_apply,Measure.smul_apply,z,smul_zero,add_zero]

theorem concrete_five (hq : q ∈ Set.Icc (3:ℝ) 6)
    (ep : 0 < η) (eu : η < 1/2) :
    ClassBounds q ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ R ∈ methods W₂,
      c * (n:ℝ)^((1:ℝ)-q/2) ≤ worst q R η n :=
  proposition_4_5_five hq ep eu match2

end Wild45

#print axioms Wild45.concrete_five
