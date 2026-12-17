import DistinctCubicFace
import JitterEnergy
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer
open PolynomialBandShift (Frame features)

def cubicAffine {p a Ω}(X:Ω→V p)(μc:V (faceCount p))(inc:Fin a↪Fin p)(sg:V a)
    (h:ℝ)(L:Fin a→V (faceCount p)→L[ℝ]ℝ)(capped:Bool)(x:Ω):V a:=fun j=>
  sg j*X x (inc j)-h*L j (faceCell capped h (X x)-μc)

theorem cubic_affine_meas {p a Ω}[MeasurableSpace Ω](X:Ω→V p)(xm:Measurable X)(μc:V (faceCount p))
    (inc:Fin a↪Fin p)(sg:V a)(h:ℝ)(L:Fin a→V (faceCount p)→L[ℝ]ℝ)(capped:Bool):
    Measurable (cubicAffine X μc inc sg h L capped):=by
  apply measurable_pi_lambda;intro j
  exact (measurable_const.mul ((measurable_pi_apply _).comp xm)).sub
    (measurable_const.mul ((L j).continuous.measurable.comp (((faceCell_meas capped h).comp xm).sub measurable_const)))

theorem on_window_equal {p a Ω}(X:Ω→V p)(μc:V (faceCount p))(inc:Fin a↪Fin p)(sg:V a)
    (h:ℝ)(L:Fin a→V (faceCount p)→L[ℝ]ℝ)(x:Ω)(hx:h*‖X x‖≤1):
    cubicAffine X μc inc sg h L true x=cubicAffine X μc inc sg h L false x:=by
  have v:faceCell true h (X x)=faceCell false h (X x):=by
    ext i;unfold faceCell;rcases (faceSlot p).symm i with _|_|_;all_goals simp [not_lt.mpr hx]
  funext j;unfold cubicAffine;rw [v]

theorem phi_change {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f g:Ω→ℝ)(fm:Measurable f)(gm:Measurable g)(S:Set Ω)(ms:MeasurableSet S)
    (eq:∀x,x∉S→f x=g x):‖phi μ f‖≤‖phi μ g‖+2*μ.real S:=by
  let k:=(fun s:ℝ=>Complex.exp ((s:ℂ)*Complex.I))
  have mk:Measurable k:=by unfold k;fun_prop
  have norm(s:ℝ):‖k s‖=1:=Complex.norm_exp_ofReal_mul_I _
  have ik(u:Ω→ℝ)(um:Measurable u):Integrable (fun x=>k (u x)) μ:=
    (integrable_const (μ:=μ) (1:ℝ)).mono' (mk.comp um).aestronglyMeasurable (ae_of_all _ (fun x=>(norm _).le))
  have d:‖(∫x,k (f x) ∂μ)-∫x,k (g x) ∂μ‖≤2*μ.real S:=by
    rw [←integral_sub (ik f fm) (ik g gm)]
    have ib:=((integrable_const (μ:=μ) (2:ℝ)).indicator ms)
    apply (norm_integral_le_of_norm_le ib (ae_of_all μ (fun x=>show ‖k (f x)-k (g x)‖≤S.indicator (fun _=>2) x by
      by_cases h:x∈S
      · rw [Set.indicator_of_mem h];exact (norm_sub_le ..).trans_eq (by rw [norm,norm];norm_num)
      · rw [Set.indicator_of_not_mem h,eq x h,sub_self,norm_zero]))).trans_eq
    rw [integral_indicator ms,setIntegral_const];simp [smul_eq_mul,mul_comm]
  have t:=norm_add_le ((∫x,k (f x) ∂μ)-∫x,k (g x) ∂μ) (∫x,k (g x) ∂μ)
  rw [sub_add_cancel] at t
  change ‖∫x,k (f x) ∂μ‖≤‖∫x,k (g x) ∂μ‖+2*μ.real S
  linarith only [t,d]

/-- Every signed and projected physical corrected numerator inherits a true
finite polynomial-band gap. Cutting the cubic input costs only the row mass
of its cutoff complement, also for a discrete conditional parent. -/
theorem physical_cubic_gap {p k d a Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (F:Frame p k d)(hd:3≤d)(X:Ω→V p)(xm:Measurable X)(μc:V (faceCount p))
    (inc:Fin a↪Fin p)(sg:V a)(h:ℝ)(L:Fin a→V (faceCount p)→L[ℝ]ℝ)
    {H b R ρ:ℝ}(Hp:0≤H)(ub:∀j,‖L j‖≤H)(sgu:∀j,|sg j|=1)(h1:|h|≤1)
    (small:|h| *(a:ℝ)*((faceCount p:ℝ)*H)≤1/2)
    (gap:∀t∈PolynomialBandShift.band b R,‖∫x,liftedPhase (fun i z=>features F i (X z)) t x ∂μ‖≤ρ)
    (t:V a)(lo:2*b≤‖t‖)(hi:‖t‖≤R/2):
    ‖phi μ (linLoad (cubicAffine X μc inc sg h L true) t)‖≤ρ+2*μ.real {x|1<h*‖X x‖}:=by
  let v:=fun i x=>features F i (X x)
  let e:=inc.trans (linearEmbed F (show 1≤d by omega))
  let D:=fun j=>cubeCoeffs F hd h (L j)
  let c:=fun j=> -(h*L j μc)
  let f:=fun z=>cubicAffine X μc inc sg h L z
  have unc:=fitted_vector_gap μ v e sg h D (0:V k) c (J:=(faceCount p:ℝ)*H) (by positivity)
    (fun j i=>(cube_coefficient_bound F hd h1 (L j) i).trans (mul_le_mul_of_nonneg_left (ub j) (by positivity))) sgu small gap t lo hi
  have eq:fittedRows v e sg h D 0 c=f false:=by
    ext x j
    simp only [fittedRows,v,e,D,c,Pi.zero_apply,sub_zero,Function.Embedding.trans_apply,linear_feature,cube_coefficients_identify,f,cubicAffine,map_sub]
    ring
  rw [eq] at unc
  have fm(z:Bool):Measurable (linLoad (f z) t):=by
    have m:=cubic_affine_meas X xm μc inc sg h L z
    unfold linLoad;apply Finset.measurable_sum;intro i _
    exact measurable_const.mul ((measurable_pi_apply _).comp m)
  let S:={x|1<h*‖X x‖}
  have ms:MeasurableSet S:=measurableSet_lt measurable_const (measurable_const.mul xm.norm)
  have q:=phi_change μ (linLoad (f true) t) (linLoad (f false) t) (fm _) (fm _) S ms (fun x nx=>by
    have hx:h*‖X x‖≤1:=not_lt.mp nx
    change (∑j,t j*cubicAffine X μc inc sg h L true x j)=(∑j,t j*cubicAffine X μc inc sg h L false x j)
    rw [on_window_equal X μc inc sg h L x hx])
  exact q.trans (add_le_add_right unc _)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.physical_cubic_gap
