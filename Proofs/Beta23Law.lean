import PaperVerified
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace SelfNormalized.Beta23Law
open MeasureTheory Set Real
open scoped ENNReal Interval
noncomputable section

def density (x:ℝ) := 12*x*(1-x)^2
def scalar : Measure ℝ :=
 (((volume.restrict (Ioc (0:ℝ) 1)).withDensity (fun x=>ENNReal.ofReal (density x))).map (fun x:ℝ=>5*x-2))

theorem integral (f:ℝ→ℝ) (h:Measurable f) :
 (∫y,f y ∂scalar)=∫x in (0:ℝ)..1, density x * f (5*x-2) := by
  unfold scalar
  rw [integral_map (by fun_prop) h.aestronglyMeasurable,intervalIntegral.integral_of_le (by norm_num)]
  have hm:Measurable density:=by unfold density;fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (ENNReal.ofReal (density x)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (show 0≤density x by unfold density;exact mul_nonneg (mul_nonneg (by norm_num) hx.1.le) (sq_nonneg _))]

private theorem calcIntegral (f F:ℝ→ℝ) (h:∀x,HasDerivAt F (density x*f (5*x-2)) x)
    (hc:Continuous f) : (∫y,f y ∂scalar)=F 1-F 0 := by
  rw [integral f hc.measurable]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · exact fun x _=>h x
  · apply Continuous.intervalIntegrable
    unfold density;fun_prop



theorem mass : (∫y:ℝ,y^0 ∂scalar)=1 := by
  have H:=calcIntegral (fun y=>y^0) (fun x=>(3:ℝ)*x^4 + (-8:ℝ)*x^3 + (6:ℝ)*x^2) (by
    intro x
    unfold density
    convert ((((hasDerivAt_pow 4 x).const_mul (3:ℝ)).add ((hasDerivAt_pow 3 x).const_mul (-8:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (6:ℝ))) using 1 <;> ring) (by fun_prop)
  norm_num at H ⊢
  exact H

theorem mean : (∫y:ℝ,y^1 ∂scalar)=0 := by
  have H:=calcIntegral (fun y=>y^1) (fun x=>(12:ℝ)*x^5 + (-36:ℝ)*x^4 + (36:ℝ)*x^3 + (-12:ℝ)*x^2) (by
    intro x
    unfold density
    convert (((((hasDerivAt_pow 5 x).const_mul (12:ℝ)).add ((hasDerivAt_pow 4 x).const_mul (-36:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (36:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-12:ℝ))) using 1 <;> ring) (by fun_prop)
  norm_num at H ⊢
  exact H

theorem variance : (∫y:ℝ,y^2 ∂scalar)=1 := by
  have H:=calcIntegral (fun y=>y^2) (fun x=>(50:ℝ)*x^6 + (-168:ℝ)*x^5 + (207:ℝ)*x^4 + (-112:ℝ)*x^3 + (24:ℝ)*x^2) (by
    intro x
    unfold density
    convert ((((((hasDerivAt_pow 6 x).const_mul (50:ℝ)).add ((hasDerivAt_pow 5 x).const_mul (-168:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (207:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-112:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (24:ℝ))) using 1 <;> ring) (by fun_prop)
  norm_num at H ⊢
  exact H

theorem skewness : (∫y:ℝ,y^3 ∂scalar)=2/7 := by
  have H:=calcIntegral (fun y=>y^3) (fun x=>(1500/7:ℝ)*x^7 + (-800:ℝ)*x^6 + (1164:ℝ)*x^5 + (-834:ℝ)*x^4 + (304:ℝ)*x^3 + (-48:ℝ)*x^2) (by
    intro x
    unfold density
    convert (((((((hasDerivAt_pow 7 x).const_mul (1500/7:ℝ)).add ((hasDerivAt_pow 6 x).const_mul (-800:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1164:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-834:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (304:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-48:ℝ))) using 1 <;> ring) (by fun_prop)
  norm_num at H ⊢
  exact H

instance : IsProbabilityMeasure scalar := by
  constructor
  have h:=mass
  simp [measureReal_def] at h
  have ht:scalar univ≠⊤:= by intro ht;rw [ht,ENNReal.toReal_top] at h;norm_num at h
  rw [← ENNReal.ofReal_toReal ht,h];norm_num

end
end SelfNormalized.Beta23Law
#print axioms SelfNormalized.Beta23Law.skewness
