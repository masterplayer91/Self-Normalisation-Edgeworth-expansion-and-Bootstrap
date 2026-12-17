import MixBoundCalc
import MixSplitCombine
/-! Uniform smoothness of the clamped residual after integration of a
density with exponential bounds on all derivatives up to order 3s. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix ContDiff

variable {p : ℕ} {κ K : ℝ}


theorem conditional_density_reg (p s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {C' : ℝ}, 0 ≤ C' → ∀ f : Vec p → ℝ, ContDiff ℝ (↑(3*s:ℕ)) f →
    (∀ k ≤ 3*s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C' * exp (-‖x‖)) →
    ∀ B : Set (Vec p), MeasurableSet B → ∀ w : State p,
      Reg (3*s) (C*C'*(1+‖w.1‖)^(3*s))
        (fun u => ∫ z, f z * accept Shield.denom B (cap s u + w + (z,0))) := by
  obtain ⟨D,dn,dr⟩ := Density.reg_fall p s (3*s) 1 zero_lt_one (Density.diff_identity p s)
  refine ⟨D,dn,?_⟩
  intro C cn f df bd B mb w
  have fall : Density.Fall (3*s) 1 C f := by
    refine ⟨df,?_⟩
    intro k hk x
    simpa only [neg_one_mul] using bd k hk x
  have eq : (fun u => ∫ z, f z * accept Shield.denom B (cap s u + w + (z,0))) =
      Density.prob s w B f := funext (Density.repr s w mb df.continuous.measurable)
  rw [eq]
  exact dr cn f fall B mb w

#print axioms conditional_density_reg
end SelfNormalized.FixedEndpoint.Mixed
