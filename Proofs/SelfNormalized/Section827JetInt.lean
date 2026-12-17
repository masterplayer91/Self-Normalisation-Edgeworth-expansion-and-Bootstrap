import SelfNormalized.Section827JetPrice
import SelfNormalized.Section827SymmetryPrediction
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

def jetCost (K a U:ℝ) (m:ℕ):=3*evenCost K*(U*(expCost a m+1))
theorem jetCost_pos (kn:0≤K) (ap:0<a) (up:0<U) (m:ℕ):0<jetCost K a U m:=by
  have h:=evenCost_pos kn
  have e:=expCost_pos ap m
  unfold jetCost
  positivity

variable [NeZero n][NeZero p] {x:Rows n p} {g:RankPlane p→ℂ}

theorem even_integral (law:runPair ν r) (damp:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (kn:0≤K) (size:∑i,normalizedSize x i^2≤K)
    (un:0≤U) (wt:spectralWeight volume a m n U g) (sym:∀z,g (flipNum z)=g z):
    |prediction volume g ν x-(∫z,g z*evenPolynomial r x z).re|≤
       jetCost K a U m*sixthWidth x:=by
  obtain ⟨int,eq⟩:=even_prediction_weight sym x (law.imp And.left And.left) wt
  let f:=fun z=>evenTransform ν x z-evenPolynomial r x z
  have fm:Measurable f:=((evenTransform_cont ν x).sub (evenPolynomial_cont r x)).measurable
  have bn:0≤3*evenCost K*sixthWidth x:=by
    have := evenCost_pos kn
    have := sixthWidth_pos x
    exact mul_nonneg (mul_nonneg (by norm_num) (evenCost_pos kn).le) (sixthWidth_pos x).le
  obtain ⟨hi,est⟩:=comb_integral ap un bn wt fm (even_remainder law damp ap kn size)
  change Integrable (fun z=>g z*evenTransform ν x z) volume at int
  have i: Integrable (fun z=>g z*evenPolynomial r x z) volume:=by
    apply (int.sub hi).congr
    filter_upwards with z
    simp only [Pi.sub_apply,f,mul_sub,sub_sub_cancel]
  have e: (∫z,g z*f z) =
      (∫z,g z*evenTransform ν x z)-(∫z,g z*evenPolynomial r x z):=by
    simp only [f,mul_sub]
    exact integral_sub int i
  change prediction volume g ν x = (∫z,g z*evenTransform ν x z).re at eq
  rw [eq,←Complex.sub_re,←e]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm ..).trans
    (est.trans_eq ?_))
  unfold jetCost
  ring

theorem gaussWeight_int (x:Rows n p) (wt:spectralWeight volume a m n U g):
    Integrable (fun z=>g z*gaussCF x z) volume:=by
  refine (weight_int wt).mono (wt.1.mul (gaussCF_cont x).measurable).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [gaussCF,norm_prod]
  exact Finset.prod_le_one (fun _ _=>norm_nonneg _) fun i _=>normal_norm _

#print axioms even_integral

end SelfNormalized.TwoRunBounds
end
