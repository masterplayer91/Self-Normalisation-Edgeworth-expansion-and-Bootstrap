import MeasurePrimitive
open Set MeasureTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {p:ℕ}{Ω:Type*} [MeasurableSpace Ω]

def corrInfluence (r v w:ℝ):ℝ:=v*w-r*(v^2+w^2)/2

/-- Derivative of correlation in the contamination direction yyᵀ−R at unit
marginal variance. This includes diagonal directions and requires no inverse
correlation matrix. -/
theorem corr_direction (r v w:ℝ):
    HasDerivAt (fun t:ℝ=>(r+t*(v*w-r))/(sqrt (1+t*(v^2-1))*sqrt (1+t*(w^2-1))))
      (corrInfluence r v w) 0:=by
  have aff(a b:ℝ):HasDerivAt (fun t:ℝ=>a+t*b) b 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  have sf(a:ℝ):HasDerivAt (fun t:ℝ=>sqrt (1+t*a)) (a/2) 0:=by simpa [div_eq_inv_mul] using (aff 1 a).sqrt (by norm_num)
  have h:=(aff r (v*w-r)).div ((sf (v^2-1)).mul (sf (w^2-1))) (by norm_num)
  convert h using 1 <;> simp [corrInfluence] <;>ring

def varianceInfluence (H R:Fin p→Fin p→ℝ)(y:Fin p→ℝ):ℝ:=
  ∑i,∑j,H i j*corrInfluence (R i j) (y i) (y j)
def quantileInfluence (H R:Fin p→Fin p→ℝ)(f:ℝ)(y:Fin p→ℝ):ℝ:=
  -varianceInfluence H R y/(2*f)
def covFitChange (H R:Fin p→Fin p→ℝ)(f:ℝ)(μ:Measure Ω)(Y:Ω→Fin p→ℝ)(i j:Fin p):ℝ:=
  -(∫y,Y y i*quantileInfluence H R f (Y y) ∂μ)-
   (∫y,Y y j*quantileInfluence H R f (Y y) ∂μ)

theorem symmetric_contraction (H:Fin p→Fin p→ℝ)(hs:∀i j,H i j=H j i)(d:Fin p→ℝ):
  (∑i,∑j,H i j*(-d i-d j))/2 = -∑i,(∑j,H i j)*d i:=by
  have e(i j):H i j*(-d i-d j)= -(H i j*d i)-(H i j*d j):=by ring
  simp_rw [e,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  have sw:(∑i,∑j,H i j*d j)=(∑i,∑j,H i j*d i):=by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [hs j i]
  rw [sw];simp_rw [Finset.sum_mul];ring

/-- Converts the Gaussian covariance derivative (one half its spatial Hessian)
into exactly B(P,a) of the manuscript, including the sign and the factor two. -/
theorem gaussian_bias_contraction (H R:Fin p→Fin p→ℝ)(hs:∀i j,H i j=H j i)
    (f:ℝ)(μ:Measure Ω)(Y:Ω→Fin p→ℝ)
    (integ:∀i,Integrable (fun y=>Y y i*varianceInfluence H R (Y y)) μ):
    (∑i,∑j,H i j*covFitChange H R f μ Y i j)/2=
      (∫y,(∑i,(∑j,H i j)*Y y i)*varianceInfluence H R (Y y) ∂μ)/(2*f):=by
  let D:=fun i=>∫y,Y y i*quantileInfluence H R f (Y y) ∂μ
  change (∑i,∑j,H i j*(-D i-D j))/2=_
  rw [symmetric_contraction H hs D]
  have dd(i):D i=-(∫y,Y y i*varianceInfluence H R (Y y) ∂μ)/(2*f):=by
    have eq(y):Y y i*quantileInfluence H R f (Y y)= -(Y y i*varianceInfluence H R (Y y))/(2*f):=by
      unfold quantileInfluence;ring
    unfold D;simp_rw [eq];rw [integral_div,integral_neg]
  simp_rw [dd]
  have ep(y):(∑i,(∑j,H i j)*Y y i)*varianceInfluence H R (Y y)=
      ∑i,(∑j,H i j)*(Y y i*varianceInfluence H R (Y y)):=by rw [Finset.sum_mul];simp [mul_assoc]
  simp_rw [ep]
  rw [integral_finset_sum _ (fun i _=>(integ i).const_mul _)]
  simp only [integral_const_mul,Finset.sum_div]
  rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro i _;ring
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.corr_direction
#print axioms SelfNormalized.EmpiricalCalibration.gaussian_bias_contraction
