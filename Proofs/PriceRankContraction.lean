import CubicContraction
import FittedRowJacobian
import FittedScoreExpectations
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalCalibration
variable {Ω:Type*} [MeasurableSpace Ω]
/-- Price contraction from the affine fitted-face score Y−h·J(Y), evaluated
before any empirical or bootstrap parent is averaged. -/
def rankCov {p:ℕ}(μ:Measure Ω)(Y J:Ω→Vec p)(i j:Fin p):ℝ:=
  -(∫x,Y x i*J x j ∂μ)-(∫x,Y x j*J x i ∂μ)

theorem integrable_variance_mark {p:ℕ}(μ:Measure Ω)(Y:Ω→Vec p)(H R:M p)
    (im:∀i j k,Integrable (fun x=>Y x i*Y x j*Y x k) μ)(i:Fin p):
    Integrable (fun y=>Y y i*varianceInfluence H R (Y y)) μ:=by
  let T:=fun (i j k:Fin p) x=>Y x i*Y x j*Y x k
  have e(x):Y x i*varianceInfluence H R (Y x)=∑a,∑b,H a b*((T i a b x)-(R a b/2)*(T i a a x+T i b b x)):=by
    unfold varianceInfluence;rw [mul_sum];apply sum_congr rfl;intro a _;rw [mul_sum];apply sum_congr rfl;intro b _;unfold T corrInfluence;ring
  simp_rw [e]
  exact integrable_finset_sum _ (fun a _=>integrable_finset_sum _ (fun b _=>((im i a b).sub (((im i a a).add (im i b b)).const_mul _)).const_mul _))

theorem rank_cov_decomposition {p:ℕ}(μ:Measure Ω)(X J:Ω→Vec p)(H R:M p)(z f:ℝ)(m:Tensor3 p)
    (me:∀i,∫x,X x i ∂μ=0)(ix:∀i,Integrable (fun x=>X x i) μ)
    (im:∀i j k,Integrable (fun x=>X x i*X x j*X x k) μ)
    (mom:∀i j k,(∫x,X x i*X x j*X x k ∂μ)=m i j k)
    (jac:∀x j,J x j=((X x j)^2-1)*z/2+quantileInfluence H R f (X x))
    (i j:Fin p):
    rankCov μ X J i j = -(z/2)*(m i j j+m i i j)+covFitChange H R f μ X i j:=by
  have cov(k l:Fin p):(∫x,X x k*J x l ∂μ)=z/2*m k l l+∫x,X x k*quantileInfluence H R f (X x) ∂μ:=by
    have iV:=integrable_variance_mark μ X H R im k
    have eV(x):X x k*quantileInfluence H R f (X x)= -(X x k*varianceInfluence H R (X x))/(2*f):=by unfold quantileInfluence;ring
    have iq:Integrable (fun x=>X x k*quantileInfluence H R f (X x)) μ:=by simp_rw [eV];exact iV.neg.div_const _
    have e(x):X x k*J x l=z/2*(X x k*X x l*X x l-X x k)+X x k*quantileInfluence H R f (X x):=by rw [jac];ring
    have I:Integrable (fun x=>z/2*(X x k*X x l*X x l-X x k)) μ:=((im k l l).sub (ix k)).const_mul (z/2)
    simp_rw [e];rw [integral_add I iq,integral_const_mul,integral_sub (im k l l) (ix k),mom,me,sub_zero]
  have perm:m j i i=m i i j:=by rw [←mom,←mom];apply integral_congr_ae;filter_upwards with x;ring
  unfold rankCov covFitChange;rw [cov i j,cov j i,perm];ring

theorem price_rank_contraction {p:ℕ}(μ:Measure Ω)(X J:Ω→Vec p)(H R:M p)(z f:ℝ)(m:Tensor3 p)
    (sym:∀i j,H i j=H j i)(me:∀i,∫x,X x i ∂μ=0)(ix:∀i,Integrable (fun x=>X x i) μ)
    (im:∀i j k,Integrable (fun x=>X x i*X x j*X x k) μ)(mom:∀i j k,(∫x,X x i*X x j*X x k ∂μ)=m i j k)
    (jac:∀x j,J x j=((X x j)^2-1)*z/2+quantileInfluence H R f (X x)):
    (∑i,∑j,H i j*rankCov μ X J i j)/2=
      -z*(∑i,∑j,H i j*(m i j j+m i i j))/4+
      (∑i,(∑j,H i j)*(∑a,∑b,H a b*(m i a b-R a b*(m i a a+m i b b)/2)))/(2*f):=by
  have t:=gaussian_bias_contraction H R sym f μ X (integrable_variance_mark μ X H R im)
  have u:=cubic_contraction μ X H R f m im mom
  have e(i j:Fin p):H i j*rankCov μ X J i j= -(z/2)*(H i j*(m i j j+m i i j))+H i j*covFitChange H R f μ X i j:=by rw [rank_cov_decomposition μ X J H R z f m me ix im mom jac];ring
  simp_rw [e,sum_add_distrib,←mul_sum]
  rw [add_div,t,u];ring

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.price_rank_contraction
