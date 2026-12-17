/-
  Plain (untilted) mean of a row-quadratic width under the product law of the weights:
  `∫ F.eval ∂(sample ν n) ≤ F.rqVar ν`, with integrability.
-/
import SelfNormalized.Section814RQMean

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n : ℕ}

theorem sq_sum_le_card (f : Fin n → ℝ) : (∑ i, f i) ^ 2 ≤ n * ∑ i, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) f
  simpa using h

theorem rq_sq_integrable (ν : ProbabilityMeasure ℝ) (f : Fin n → ℝ → ℝ)
    (hm : ∀ i, Measurable (f i)) (h2 : ∀ i, Integrable (fun y => f i y ^ 2) (ν : Measure ℝ)) :
    Integrable (fun w : Vec n => (∑ i, f i (w i)) ^ 2) (sample ν n) := by
  have hI : Integrable (fun w : Vec n => (n : ℝ) * ∑ i, f i (w i) ^ 2) (sample ν n) :=
    (integrable_finset_sum _ fun i _ =>
      pi_coord_integrable (fun _ => (ν : Measure ℝ)) i (h2 i)).const_mul _
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((Finset.measurable_sum _ fun i _ => (hm i).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_sum_le_card (fun i => f i (w i))

theorem RQ.eval_integrable {ν : ProbabilityMeasure ℝ} {F : RQ n} (hF : F.Good ν) :
    Integrable F.eval (sample ν n) := by
  show Integrable (fun w => rqFull F.ψ F.φ w) (sample ν n)
  unfold rqFull
  exact (integrable_finset_sum _ fun i _ =>
      pi_coord_integrable (fun _ => (ν : Measure ℝ)) i (hF.ψi i)).add
    (integrable_finset_sum _ fun k _ => rq_sq_integrable ν (F.φ k) (hF.φm k) (hF.φ2 k))

theorem RQ.integral_le {ν : ProbabilityMeasure ℝ} {F : RQ n} (hF : F.Good ν) :
    ∫ w, F.eval w ∂(sample ν n) ≤ F.rqVar ν := by
  show ∫ w, rqFull F.ψ F.φ w ∂(sample ν n) ≤ _
  have hψ : ∀ i, Integrable (fun w : Vec n => F.ψ i (w i)) (sample ν n) := fun i =>
    pi_coord_integrable (fun _ => (ν : Measure ℝ)) i (hF.ψi i)
  have hφ : ∀ k, Integrable (fun w : Vec n => (∑ i, F.φ k i (w i)) ^ 2) (sample ν n) := fun k =>
    rq_sq_integrable ν (F.φ k) (hF.φm k) (hF.φ2 k)
  unfold rqFull RQ.rqVar
  rw [integral_add (integrable_finset_sum _ fun i _ => hψ i) (integrable_finset_sum _ fun k _ => hφ k),
    integral_finset_sum _ (fun i _ => hψ i), integral_finset_sum _ (fun k _ => hφ k)]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ =>
    pi_coord_integral (fun _ => (ν : Measure ℝ)) i (F.ψ i))) (Finset.sum_le_sum fun k _ => ?_)
  have h := pi_sq_sum_le (fun _ => (ν : Measure ℝ)) Finset.univ (F.φ k) (hF.φm k) (hF.φi k) (hF.φ2 k)
  refine h.trans (add_le_add le_rfl ?_)
  have : |∑ i, ∫ y, F.φ k i y ∂(ν : Measure ℝ)| ≤ ∑ i, |∫ y, F.φ k i y ∂(ν : Measure ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

end Section811
end OrdinaryWildThreeHalves
