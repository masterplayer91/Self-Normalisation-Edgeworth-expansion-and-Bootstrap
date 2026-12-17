/-
  Sampling the weights preserves the envelope assumed of their law. One can
  impose the envelope on a good event without increasing its failure price.
  The deterministic unweighted sample also satisfies this envelope.
-/
import SelfNormalized.Section816InnerWeights

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ} {n : ℕ}

theorem weight_bound_one (hw : weightClass ν B) : 1 ≤ B := by
  have h := weight_bound_pos hw
  have hi : (∫ y, y ^ 2 ∂(ν : Measure ℝ)) ≤ ∫ _y, B ^ 2 ∂(ν : Measure ℝ) := by
    refine integral_mono_ae (weight_pow_integrable hw 2) (integrable_const _) ?_
    filter_upwards [hw.2.2] with y hy
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp [hw.2.1, integral_const, measureReal_def] at hi
  rwa [abs_of_pos h] at hi

def weightBox (n : ℕ) (B : ℝ) : Set (Vec n) := {w | ∀ i, |w i| ≤ B}

theorem weightBox_one (hw : weightClass ν B) : (1 : Vec n) ∈ weightBox n B :=
  fun _ => by simpa using weight_bound_one hw

theorem weightBox_measurable (n : ℕ) (B : ℝ) : MeasurableSet (weightBox n B) := by
  simp only [weightBox, Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (measurable_pi_apply i).abs measurable_const

theorem weightBox_ae (hw : weightClass ν B) (n : ℕ) :
    ∀ᵐ w ∂(sample ν n), w ∈ weightBox n B := by
  exact ae_all_iff.mpr fun i => (sample_row_preserving ν i).quasiMeasurePreserving.ae hw.2.2

theorem weightBox_cost (hw : weightClass ν B) (S : Set (Vec n)) :
    (sample ν n).real (S ∩ weightBox n B)ᶜ = (sample ν n).real Sᶜ := by
  apply measureReal_congr
  filter_upwards [weightBox_ae hw n] with w hw'
  apply propext
  change w ∈ (S ∩ weightBox n B)ᶜ ↔ w ∈ Sᶜ
  simp [hw']

end Section811
end OrdinaryWildThreeHalves
