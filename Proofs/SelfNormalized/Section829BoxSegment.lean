import SelfNormalized.Section826WeightSegment
import SelfNormalized.Section828Log
import Mathlib.Analysis.Calculus.MeanValue
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
variable {D a b c s r H δ : ℝ}

theorem linear_local {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f v:ℝ→E} (dn:0≤D)
    (hd:∀t∈uIcc b a,HasDerivAt f (v t) t)
    (lp:∀t∈uIcc b a,∀x∈uIcc b a,‖v t-v x‖≤D*|t-x|):
    ‖f a-f b-(a-b)•v b‖≤D*|a-b|^2:=by
  have lc:LipschitzOnWith ⟨D,dn⟩ v (uIcc b a):=by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht x hx
    rw [dist_eq_norm,Real.dist_eq]
    exact lp t ht x hx
  have ci:IntervalIntegrable v volume b a:=lc.continuousOn.intervalIntegrable
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt hd ci,
    ←intervalIntegral.integral_const,←intervalIntegral.integral_sub ci intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*|a-b|) ?_).trans_eq (by ring)
  intro t ht
  have u:=uIoc_subset_uIcc ht
  exact (lp t u b left_mem_uIcc).trans
    (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc u) dn)

theorem seg_value (s:ℝ) (ha:a∈Icc 0 D):
    ‖segmentProfile s a‖≤2*(2+D)*(1/(1+|s|)):=by
  have cont:Continuous (segmentWave s):=by unfold segmentWave;fun_prop
  have int:IntervalIntegrable (fun x=>segmentWave s x*(-(s:ℂ)*Complex.I)) volume (-a) a:=
    (cont.mul continuous_const).intervalIntegrable ..
  have eq:segmentProfile s a*(-(s:ℂ)*Complex.I)=segmentWave s a-segmentWave s (-a):=by
    rw [segmentProfile_eq s a ha.1,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (neg_le_self ha.1),←intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>segmentWave_deriv s x) int
  have h:=norm_sub_le (segmentWave s a) (segmentWave s (-a))
  rw [←eq,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,segmentWave_norm,segmentWave_norm] at h
  have g:=segmentProfile_bound s a 0
  rw [norm_iteratedFDeriv_zero,pow_zero,mul_one,abs_of_nonneg ha.1] at g
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [h,g,ha.2]

def segSlope (s a:ℝ):ℂ:=segmentWave s a+segmentWave (-s) a

theorem seg_slope (s a:ℝ):‖segSlope s a‖≤2:=by
  simpa [segSlope,segmentWave_norm,one_add_one_eq_two] using
    norm_add_le (segmentWave s a) (segmentWave (-s) a)

theorem seg_diff (s a b:ℝ):‖segmentProfile s a-segmentProfile s b‖≤2*|a-b|:=by
  rw [←Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _=>(segmentProfile_deriv s x).hasDerivWithinAt)
    (fun x _=>seg_slope s x) (mem_univ _) (mem_univ _)

theorem seg_linear (s a b:ℝ):
    ‖segmentProfile s a-segmentProfile s b-(↑(a-b):ℂ)*segSlope s b‖≤2*|s| * |a-b|^2:=by
  have lp (u t x:ℝ):‖segmentWave u t-segmentWave u x‖≤|u| * |t-x|:=by
    rw [←Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _=>(segmentWave_deriv u y).hasDerivWithinAt) ?_ (mem_univ _) (mem_univ _)
    intro y _
    simp only [norm_mul,norm_neg,segmentWave_norm,Complex.norm_I,one_mul,mul_one,
      Complex.norm_real,Real.norm_eq_abs,le_refl]
  rw [←Complex.real_smul]
  refine linear_local (by positivity) (fun t _=>segmentProfile_deriv s t) ?_
  intro t _ x _
  unfold segSlope
  rw [add_sub_add_comm]
  have g:=lp (-s) t x
  rw [abs_neg] at g
  exact (norm_add_le ..).trans ((add_le_add (lp s t x) g).trans_eq (by ring))

end SelfNormalized.TwoRunBounds.Pop
end
