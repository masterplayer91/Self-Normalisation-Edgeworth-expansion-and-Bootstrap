import SelfNormalized.Section827CombAdjust
import SelfNormalized.Section827JetInt
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap momentBound)
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u a b K H M U C L ρ η κ : ℝ}

variable [NeZero n] [NeZero p] {x:Rows n p} {g:RankPlane p→ℂ}
theorem jet_prediction (law:runPair ν r) (damp:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (kn:0≤K) (size:∑ i,normalizedSize x i^2≤K)
    (un:0≤U) (wt:spectralWeight volume a m n U g) (sym:∀ z,g (flipNum z)=g z):
    |prediction volume g ν x - ((∫ z,g z*gaussCF x z).re+jetAdjustment g r x)| ≤ jetCost K a U m*sixthWidth x:=by
  have hr:|r|≤5:=by rcases law with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [abs_le]
  have i:=(jet_adjust kn size damp ap un wt hr).1
  have h:=even_integral law damp ap kn size un wt sym
  have e:(fun z=>g z*evenPolynomial r x z) = fun z=>g z*gaussCF x z+
    g z*(polynomialLayer r x z 1+polynomialLayer r x z 2):=by
    funext z;rw [evenPolynomial,add_assoc,mul_add]
  rw [e,integral_add (gaussWeight_int x wt) i,Complex.add_re] at h
  exact h
#print axioms jet_prediction

end SelfNormalized.TwoRunBounds
end
