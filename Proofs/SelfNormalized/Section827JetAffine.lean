import SelfNormalized.Section827JetLayers
import SelfNormalized.Section827CombFreq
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

theorem polynomial_cont (x:Rows n p) (r:ℝ) (k:ℕ):
    Continuous (polynomialLayer r x · k):=by
  unfold polynomialLayer
  apply continuous_finset_sum
  intro D _
  refine Continuous.mul ?_ (gaussCF_cont x)
  by_cases h:k=1
  · simp only [baseCorrection,if_pos h,jetQuartic,evenSymbol,phaseS,phaseT]
    fun_prop
  by_cases l:k=2
  · simp only [baseCorrection,if_neg h,if_pos l,jetCubic,oddSymbol,phaseS,phaseT]
    fun_prop
  simp only [baseCorrection,if_neg h,if_neg l]
  exact continuous_const

theorem evenPolynomial_cont (r:ℝ) (x:Rows n p):
    Continuous (evenPolynomial r x):=
  ((gaussCF_cont x).add (polynomial_cont x r 1)).add (polynomial_cont x r 2)

theorem evenTransform_cont (ν:ProbabilityMeasure ℝ) (x:Rows n p):
    Continuous (evenTransform ν x):=by
  have q:Continuous (runCF ν x):=(plane_continuous_transform ν
    (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) (rawFeature p 4)
      x ∅ (degreeSlots p 1) (degreeSlots p 2)).comp (scaled_continuous ..)
  have e:runApprox ν x=fun z=>runCF ν x z-thirdError ν x z:=by
    funext z
    exact (sub_sub_cancel _ _).symm
  have m:Continuous (runApprox ν x):=e.symm ▸ q.sub (third_continuous ν x)
  have u:Continuous (flipNum (p:=p)):=by unfold flipNum;fun_prop
  exact (m.add (m.comp u)).div_const _

@[simp] theorem polynomial_three (x:Rows n p) (z:RankPlane p) (r:ℝ):
    polynomialLayer r x z 3=0:=by simp [polynomialLayer,baseCorrection]

/-- No coefficient extraction error arises from the affine interpolation
at r=1. The term involving two distinct cubic factors is independent of r. -/
theorem polynomial_affine (x:Rows n p) (z:RankPlane p) :
    ((8:ℂ)*evenPolynomial 3 x z-5*evenPolynomial (21/5) x z)/3=evenPolynomial 1 x z:=by
  have q:8*polynomialLayer 3 x z 1-5*polynomialLayer (21/5) x z 1=
      3*polynomialLayer 1 x z 1:=by
    unfold polynomialLayer
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D hD
    obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hD).2
    simp only [baseCorrection,if_true,Finset.prod_singleton,jetQuartic,evenSymbol]
    push_cast;ring
  have t(u:ℝ):polynomialLayer u x z 2=polynomialLayer 1 x z 2:=by
    simp [polynomialLayer,baseCorrection]
  rw [evenPolynomial,evenPolynomial,evenPolynomial,t 3,t (21/5)]
  linear_combination q/3

#print axioms polynomial_affine

end SelfNormalized.TwoRunBounds
end
