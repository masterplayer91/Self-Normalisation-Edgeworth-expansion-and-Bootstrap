import SelfNormalized.Section826BoxProduct
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff FourierTransform
open VectorFourier
variable {f:RankPlane p→ℂ} {s:NumSpace p}

/-- Decay of the partial transform implies integrability on *every*
numerator slice, with all scatter moments through degree twelve. -/
theorem scatter_order_integrable (hf:SmoothBand m k n H f)
    (hs:‖s‖≤(n:ℝ)^m) (j:ℕ) (hj:j≤12):
    Integrable (fun t:ScatterSpace p=>‖t‖^j*‖scatterWeight m n f (s,t)‖) volume:=by
  have lt : (Module.finrank ℝ (ScatterSpace p):ℝ)<(planeTail p 2:ℝ):=by
    rw [Module.finrank_pi]
    unfold planeTail
    norm_num
  have i:=integrable_one_add_norm (μ:=volume) lt
  let C:=scatterFactor p*2^scatterOrder p*H*(1+‖s‖)^k
  have gm:Measurable (fun t:ScatterSpace p=>scatterWeight m n f (s,t)):=
    (measurable_scatterWeight hf.1 _ _).comp (measurable_const.prodMk measurable_id)
  refine (i.const_mul C).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · exact (measurable_norm.pow_const _).mul gm.norm
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h:= (smoothBand_decay hf).2.2 (s,t) hs
  simp only [C,scatterOrder,pow_add] at h ⊢
  have le:‖t‖^j≤(1+‖t‖)^12:=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (by simp) hj)
  refine le_trans ?_ h
  rw [mul_comm (‖t‖^j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (by positivity)) (norm_nonneg _)

theorem scatter_integrable_zero (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m):
    Integrable (fun t:ScatterSpace p=>scatterWeight m n f (s,t)) volume:=by
  have gm:Measurable (fun t:ScatterSpace p=>scatterWeight m n f (s,t)):=
    (measurable_scatterWeight hf.1 _ _).comp (measurable_const.prodMk measurable_id)
  exact (integrable_norm_iff gm.aestronglyMeasurable).mp
    (by simpa using scatter_order_integrable hf hs 0 (by decide))

def scatterDual (p:ℕ):ScatterSpace p →L[ℝ] ScatterSpace p →L[ℝ] ℝ:=
  (-(2*π)⁻¹) • coordPair (degreeSlots p 2)

theorem scatterDual_apply (t y:ScatterSpace p):
    scatterDual p t y = -(2*π)⁻¹ * (∑i,t i*y i):=by
  simp [scatterDual,coordPair_apply]

theorem inverse_slice (hf:SmoothBand m k n H f) (hs:‖s‖≤(n:ℝ)^m):
    (fun y=>f (s,y)) =
    fourierIntegral 𝐞 volume (scatterDual p).toLinearMap₂
      (fun t=>scatterWeight m n f (s,t)):=by
  funext y
  let u:=fun x=>f (s,x)
  obtain ⟨hc,hj,_,_⟩:=hf.2 s hs
  have iu:Integrable u volume:=by
    refine (hj 0 (Nat.zero_le _)).norm.mono' hc.continuous.aestronglyMeasurable ?_
    filter_upwards with x
    exact le_of_eq norm_iteratedFDeriv_zero.symm
  have unit:IsUnit (scatterFactor p:ℂ):=by
    rw [isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
    unfold scatterFactor
    positivity
  have ig:=scatter_integrable_zero hf hs
  simp only [scatterWeight,if_pos hs] at ig
  have it:Integrable (scatterTransform u) volume:=(integrable_const_mul_iff unit _).mp ig
  refine (scatterTransform_inverse hc.continuous iu it y).symm.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
  change _ = Complex.exp (↑(2*π* -(scatterDual p t y))*Complex.I)*scatterWeight m n f (s,t)
  rw [scatterDual_apply,neg_mul,neg_neg,mul_inv_cancel_left₀ (by positivity),
    scatterWeight,if_pos hs]
  unfold scatterFactor
  ring

#print axioms inverse_slice

end SelfNormalized.TwoRunBounds
end
