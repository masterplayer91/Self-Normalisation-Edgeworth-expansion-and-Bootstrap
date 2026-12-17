import SignedCentral
import FixedFrozenEnergy
open MeasureTheory ProbabilityTheory Real Complex Finset
open scoped Matrix BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments ShiftedInversion OperatorCylinder Specification FixedDimension ProjectionDisk CutProjection RowCoefficient

/-- The population cubic on the contour, retaining every mixed third moment. -/
theorem cubic_transform {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→V k)
    (T:Fin k→Fin k→Fin k→ℝ)(xi:∀i j l,Integrable (fun x=>X x i*X x j*X x l) μ)
    (co:∀i j l,(∫x,X x i*X x j*X x l ∂μ)=T i j l)(a ξ:V k):
    (∫x,(contourLoad X a ξ x)^3 ∂μ)=∑i,∑j,∑l,contour a ξ i*contour a ξ j*contour a ξ l*(T i j l:ℂ):=by
  let z:=contour a ξ
  let w:=fun (i j l:Fin k) x=>z i*z j*z l*((X x i*X x j*X x l:ℝ):ℂ)
  have pw(x):(contourLoad X a ξ x)^3=∑i,∑j,∑l,w i j l x:=by
    dsimp only [contourLoad,w,z]
    rw [pow_succ,sq,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro j _
    rw [Finset.mul_sum,Finset.sum_mul];apply sum_congr rfl;intro l _;push_cast;ring
  have iw(i j l):Integrable (w i j l) μ:=((xi i j l).ofReal).const_mul _
  simp_rw [pw]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>integrable_finset_sum _ (fun l _=>iw i j l)))]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun l _=>iw i j l))]
  apply sum_congr rfl;intro j _
  rw [integral_finset_sum _ (fun l _=>iw i j l)]
  apply sum_congr rfl;intro l _;dsimp only [w,z]
  rw [integral_const_mul,integral_complex_ofReal,co]

theorem source_cubic {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→V k)(P:RowLaw k)
    (ix:∀j,Integrable (fun x=>X x j) μ)(xc:∀j,∫x,X x j ∂μ=0)
    (xi:∀i j l,Integrable (fun x=>X x i*X x j*X x l) μ)
    (co:∀i j l,(∫x,X x i*X x j*X x l ∂μ)=third P i j l)
    {n:ℕ}(hn:0<n)(ξ:V k):
    let h:=(sqrt (n:ℝ))⁻¹
    (n:ℂ)*(∫x,src X h ξ x+(src X h ξ x)^3/6 ∂μ)=
      (h:ℂ)*firstTerm P univ 0 (contour 1 ξ):=by
  intro h
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have ns:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have cns:(n:ℂ)*(h:ℂ)^2=1:=by exact_mod_cast ns
  have iu:Integrable (src X h ξ) μ:=(integrable_finset_sum _ (fun j _=>(ix j).ofReal.const_mul (contour 1 ξ j))).const_mul _
  have it:Integrable (fun x=>(contourLoad X 1 ξ x)^3) μ:=by
    let z:=contour 1 ξ
    have eq(x):(contourLoad X 1 ξ x)^3=∑i,∑j,∑l,z i*z j*z l*((X x i*X x j*X x l:ℝ):ℂ):=by
      dsimp only [contourLoad,z];rw [pow_succ,sq,Finset.sum_mul,Finset.sum_mul]
      apply sum_congr rfl;intro i _;rw [Finset.mul_sum];apply sum_congr rfl;intro j _
      rw [Finset.mul_sum,Finset.sum_mul];apply sum_congr rfl;intro l _;push_cast;ring
    simp_rw [eq];exact integrable_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>integrable_finset_sum _ fun l _=>(xi i j l).ofReal.const_mul _
  have iz:Integrable (fun x=>(src X h ξ x)^3/6) μ:=by
    simp only [src,mul_pow];exact (it.const_mul _).div_const _
  rw [integral_add iu iz,source_center μ X ix xc,zero_add]
  simp only [firstTerm,Pi.zero_apply,ofReal_zero,mul_zero,zero_mul,sum_const_zero,zero_div,sub_zero,src,mul_pow]
  rw [integral_div,integral_const_mul,cubic_transform μ X _ xi co]
  linear_combination (h:ℂ)*(∑i,∑j,∑l,contour 1 ξ i*contour 1 ξ j*contour 1 ξ l*(third P i j l:ℂ))/6*cns
#print axioms source_cubic
end SelfNormalized.EmpiricalCube
