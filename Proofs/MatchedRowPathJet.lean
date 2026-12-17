import PrimitivePair
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open MeasureTheory
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace Ω]

/-- Native row path, including the finite-population cubic and quartic entries. -/
def polynomialRowPath (z u s k l:E)(t:ℝ):E:=z+t•u+t^2•s+t^3•k+t^4•l
def rowPathVelocity (u s k l:E)(t:ℝ):E:=u+(2*t)•s+(3*t^2)•k+(4*t^3)•l

private theorem rowPathDeriv (z u s k l:E)(t:ℝ):
    HasDerivAt (polynomialRowPath z u s k l) (rowPathVelocity u s k l t) t:=by
  have d₂:HasDerivAt (fun x:ℝ=>x^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
  have d₃:HasDerivAt (fun x:ℝ=>x^3) (3*t^2) t:=by simpa using hasDerivAt_pow 3 t
  have d₄:HasDerivAt (fun x:ℝ=>x^4) (4*t^3) t:=by simpa using hasDerivAt_pow 4 t
  simpa only [polynomialRowPath,rowPathVelocity,one_smul] using (((((hasDerivAt_id t).smul_const u).const_add z).add (d₂.smul_const s)).add (d₃.smul_const k)).add (d₄.smul_const l)

private theorem velocityAtZero (u s k l:E):HasDerivAt (rowPathVelocity u s k l) ((2:ℝ)•s) 0:=by
  have d₂:HasDerivAt (fun x:ℝ=>3*x^2) 0 0:=by simpa using (hasDerivAt_pow 2 (0:ℝ)).const_mul 3
  have d₃:HasDerivAt (fun x:ℝ=>4*x^3) 0 0:=by simpa using (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
  simpa only [rowPathVelocity,zero_smul,add_zero,mul_one] using
     (((((hasDerivAt_id (0:ℝ)).const_mul 2).smul_const s).const_add u).add (d₂.smul_const k)).add (d₃.smul_const l)

/-- Through degree two a genuinely rescaled physical mark depends only on
the linear row, the quadratic row, and the square of the linear row. -/
theorem native_path_low_jets {f:E→ℝ}(sf:ContDiff ℝ 2 f)(z u s k l:E):
    let F:=fun t=>f (polynomialRowPath z u s k l t)
    iteratedDeriv 0 F 0=f z ∧ iteratedDeriv 1 F 0=fderiv ℝ f z u ∧
    iteratedDeriv 2 F 0=fderiv ℝ (fderiv ℝ f) z u u+2*fderiv ℝ f z s:=by
  intro F
  let v:=rowPathVelocity u s k l
  let γ:=polynomialRowPath z u s k l
  have γ₀:γ 0=z:=by simp [γ,polynomialRowPath]
  have v₀:v 0=u:=by simp [v,rowPathVelocity]
  have first:deriv F=fun t=>fderiv ℝ f (γ t) (v t):=
    funext fun t=>((sf.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (rowPathDeriv z u s k l t)).deriv
  have diff:Differentiable ℝ (fderiv ℝ f):=(sf.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  have df:=((diff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (rowPathDeriv z u s k l 0)).clm_apply (velocityAtZero u s k l)
  refine ⟨by simp [F,γ,polynomialRowPath],by simp [first,γ₀,v₀],?_⟩
  rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,first]
  change deriv (fun t=>fderiv ℝ f (γ t) (v t)) 0=_
  change HasDerivAt (fun t=>fderiv ℝ f (γ t) (v t)) ((fderiv ℝ (fderiv ℝ f) (γ 0) (v 0)) (v 0) + fderiv ℝ f (γ 0) ((2:ℝ)•s)) 0 at df
  rw [df.deriv,γ₀,v₀,map_smul,smul_eq_mul]

/-- All three lower Taylor coefficients have zero *signed* expectation when
the linear/quadratic row marks and the covariance of the numerator match.
The cubic/quartic marks may follow different laws and be arbitrarily dependent. -/
theorem signed_lower_jets (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)
    (mt:MatchedPrimitives μ m)(K L:Bool→Ω→E){f:E→ℝ}(sf:ContDiff ℝ 2 f)(z:E):
    let F:=fun b x t=>f (polynomialRowPath z (m.u b x) (m.s b x) (K b x) (L b x) t)
    (∫x,iteratedDeriv 0 (F true x) 0+iteratedDeriv 1 (F true x) 0+iteratedDeriv 2 (F true x) 0/2 ∂μ)=
       ∫x,iteratedDeriv 0 (F false x) 0+iteratedDeriv 1 (F false x) 0+iteratedDeriv 2 (F false x) 0/2 ∂μ :=by
  intro F
  have one(b x):iteratedDeriv 0 (F b x) 0+iteratedDeriv 1 (F b x) 0+iteratedDeriv 2 (F b x) 0/2=m.Q b x f z:=by
    have h:=native_path_low_jets sf z (m.u b x) (m.s b x) (K b x) (L b x)
    rw [h.1,h.2.1,h.2.2,Marks.Q,two_dir _ _ sf]
    change _=f z+fderiv ℝ f z (m.u b x+m.s b x)+_
    rw [map_add];ring
  simp_rw [one]
  exact primitiveMean mt sf z
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.signed_lower_jets
