import ActualMarkSeparation
namespace SelfNormalized.FullMixtureLaw
open MeasureTheory Set Finset
open scoped ENNReal NNReal
noncomputable section
/-- Exact distribution of a sample of independent finite mixtures, expanded over its labels. -/
theorem sample {I J E:Type*} [Fintype I] [DecidableEq I] [Fintype J] [MeasurableSpace E]
    (ν:I→J→Measure E) [∀i j,IsProbabilityMeasure (ν i j)]
    (w:I→J→ℝ≥0) :
    Measure.pi (fun i=>∑ j,(w i j:ℝ≥0∞) • ν i j) =
      ∑ v:I→J,(∏ i,(w i (v i):ℝ≥0∞)) • Measure.pi (fun i=>ν i (v i)) := by
  classical
  letI (i:I) : IsFiniteMeasure (∑ j,(w i j:ℝ≥0∞) • ν i j) := ⟨by
    rw [Measure.finset_sum_apply]; simp [Measure.smul_apply, ENNReal.sum_lt_top]⟩
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.prod_mul_distrib]
end
end SelfNormalized.FullMixtureLaw
#print axioms SelfNormalized.FullMixtureLaw.sample
