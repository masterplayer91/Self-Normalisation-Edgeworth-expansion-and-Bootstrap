import Theorem43SingleEven

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (Parameters Data curve)
variable {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z:ℝ}

/-- Apply the ordinary component of the weighted estimate directly to the
full sample. Unlike the crossing bound, the mean requires no sample split. -/
theorem mean_all (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (V:ℝ):
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    Charge (sample P n) (allWidth n P A s z V) (L * rate n p^2) := by
  have bn:=total_nn_cost h.moment U η z V
  refine ⟨totalCost M U η z V+1,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  have w:=(total_estimate (show n≤3*n by omega) (Move.design data) fac
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt zn central h.moment V).1
  exact ⟨w.meas,w.nn,w.int,w.est.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))⟩

end OrdinaryWildThreeHalves.EvenFit
end
