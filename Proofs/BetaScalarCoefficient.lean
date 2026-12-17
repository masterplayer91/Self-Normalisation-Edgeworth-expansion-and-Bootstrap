import BetaRemainder
import GaussianPolynomialTail
namespace SelfNormalized.BetaScalarCoefficient
open MeasureTheory ProbabilityTheory Real Filter Set Finset Specification BetaPopulation ProjectedSandwich
open PositiveScalar ScalarEdgeworth DeletedGaussianTail
open scoped Topology
noncomputable section
def uni (W:MvPolynomial (Fin 1) ℝ):Polynomial ℝ:=
 ∑ d∈W.support,Polynomial.monomial (d 0) (W.coeff d)
theorem degree_bound (W:MvPolynomial (Fin 1) ℝ):(uni W).natDegree≤W.totalDegree:=by
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro d hd
 apply (Polynomial.natDegree_monomial_le (W.coeff d)).trans
 have h:=MvPolynomial.le_totalDegree hd
 rw [Finsupp.sum_fintype _ (fun _ e=>e) (fun _=>rfl),Fin.sum_univ_one] at h
 exact h
theorem eval_uni (W:MvPolynomial (Fin 1) ℝ) (y:Vec 1):(uni W).eval (y 0)=MvPolynomial.eval y W:=by
 unfold uni
 rw [Polynomial.eval_finset_sum]
 conv_rhs=>rw [W.as_sum,map_sum]
 apply sum_congr rfl;intro d hd
 simp [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_one]
theorem gaussian_integral (P:Polynomial ℝ) (x:ℝ):
 (∫y in Ioi x,P.eval y ∂gaussianReal 0 1)=∫y in Ioi x,P.eval y*density y:=by
 rw [←integral_indicator measurableSet_Ioi,integral_gaussianReal_eq_integral_smul (by norm_num:(1:NNReal)≠0),←integral_indicator measurableSet_Ioi]
 apply integral_congr_ae;filter_upwards with y
 by_cases hy:y∈Ioi x <;> simp [Set.indicator,hy,density,mul_comm]
def upper (x:ℝ):Set (Vec 1):={y|x<y 0}

theorem actual (s j:ℕ):∃c:ℝ, Tendsto (fun x:ℝ=>
 signedCoefficient (row 1) gaussianIdentity (upper x) s j/(x^(3*j)*Q x)) atTop (𝓝 c) := by
 obtain ⟨std,sp,fac⟩:=geometry 1
 obtain ⟨W,deg,_,repr⟩:=(Manuscript.coefficient_structure (row 1) gaussianIdentity (by norm_num:(0:ℝ)<1) (by norm_num:(0:ℝ)<1) std sp fac s j).1
 have law:=factorLaw_marginal (k:=1) gaussianIdentity (by intro i;simp [Matrix.mul_apply,gaussianIdentity,Fin.sum_univ_one,Subsingleton.elim i 0]) 0
 have h:=GaussianTailCoefficient.normalized_polynomial (uni W) (3*j) ((degree_bound W).trans deg)
 refine ⟨_,h.congr (fun x=>?_ )⟩
 congr 1
 rw [←gaussian_integral,repr (upper x) (measurableSet_lt measurable_const (measurable_pi_apply 0)),←law]
 rw [setIntegral_map measurableSet_Ioi (uni W).continuous.measurable.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable]
 apply setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_pi_apply 0));intro y _
 exact eval_uni W y
end
end SelfNormalized.BetaScalarCoefficient
#print axioms SelfNormalized.BetaScalarCoefficient.actual
