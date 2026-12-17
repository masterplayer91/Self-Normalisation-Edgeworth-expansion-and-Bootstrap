import HD44.Six
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open Wild45
theorem ac1 : (W₁ : Measure ℝ) ≪ volume := by
  change U.map (fun z => 4*z-1) ≪ volume
  have r : U ≪ (volume:Measure ℝ) := (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  refine (r.map (show Measurable (fun z : ℝ => 4*z-1) by fun_prop)).trans ?_
  rw [show (fun z : ℝ => 4*z-1) = (fun w => w+(-1)) ∘ (fun z => 4*z) from rfl,
       ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left (by norm_num)]
  exact (Measure.smul_absolutelyContinuous.map (by fun_prop)).trans
    (quasiMeasurePreserving_add_right (volume:Measure ℝ) (-1)).absolutelyContinuous

theorem ac2 : (W₂ : Measure ℝ) ≪ volume := by
  intro E h
  have z (S : Set ℝ) : (volume.restrict S) E = 0 :=
    le_antisymm ((Measure.restrict_le_self E).trans h.le) bot_le
  change run2 E = 0
  simp only [run2,Measure.add_apply,Measure.smul_apply,z,smul_zero,add_zero]

end HD44.Six
