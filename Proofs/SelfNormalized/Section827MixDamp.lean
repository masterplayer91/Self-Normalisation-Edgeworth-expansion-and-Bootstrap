import SelfNormalized.Section827PopMix
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


def mixRate (b ρ:ℝ):ℝ:=damping b ρ / (4*(1+damping b ρ))

theorem mixRate_pos (bp:0<b) (ru:ρ<1):0<mixRate b ρ:=by
  have h:=damping_pos bp ru
  unfold mixRate;positivity

theorem mixRate_le (bp:0<b) (ru:ρ<1):mixRate b ρ≤damping b ρ:=by
  have h:=damping_pos bp ru
  apply div_le_self h.le
  linarith

theorem exp_payment (x:ℝ) (xn:0≤x):x≤(1-exp (-x))*(1+x):=by
  have e:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [←exp_add,neg_add_cancel,exp_zero] at e
  linarith

theorem gaussian_vs_cos (s:ℝ):exp (-s^2/2)≤(3+cos s)/4:=by
  have sn:0≤s^2/2:=by positivity
  have e:=exp_payment _ sn
  rw [← neg_div] at e
  have f:exp (-s^2/2)≤1:=exp_le_one_iff.mpr (by linarith)
  rcases le_total (s^2/2) 1 with h|h
  · nlinarith only [e,Real.one_sub_sq_div_two_le_cos (x:=s),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr f)]
  · nlinarith only [e,Real.neg_one_le_cos s,
      mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (-s^2/2)).le]

theorem mixture_light (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    ‖mixture P n z‖≤(3+‖actual P n (z.1,0)‖)/4:=by
  let μ:Measure (Fin p→ℝ):=P
  letI:IsProbabilityMeasure μ:=P.prop
  let f:=lin n z
  have fm:Measurable f:=lin_meas n z
  have ie:Integrable (fun x=>Complex.exp ((f x:ℂ)*Complex.I)) μ:=by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have re : (phi μ f).re = ∫x,cos (f x) ∂μ:=by
    simpa only [phi,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using (integral_re ie).symm
  have ic : Integrable (fun x=>cos (f x)) μ:=
    (integrable_const (μ:=μ) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => abs_cos_le_one (f x))
  have ia:Integrable (fun x=>mixArm (lin n z x) (quad n z x)) μ:=
    (integrable_const (μ:=μ) (1:ℝ)).mono' (mixArm_meas n z).aestronglyMeasurable
      (ae_of_all _ fun _ => mixArm_le ..)
  have eq:actual P n (z.1,0)=phi μ f:=by
    unfold actual
    congr 1
    funext x
    rw [show quad n (z.1,0) x=0 by simp [quad],add_zero]
    rfl
  unfold mixture
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ia.norm
    (((integrable_const (3:ℝ)).add ic).div_const 4) (fun x=>?_)).trans ?_)
  · rw [mixArm_norm];exact gaussian_vs_cos _
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ic,integral_const,measureReal_univ_eq_one,
    one_smul,←re,eq]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (Complex.re_le_norm _)) (by norm_num)

theorem mixture_damping [NeZero p] (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z:RankPlane p):
    ‖mixture P n z‖ ≤ exp (-mixRate b ρ*min 1 (firstEnergy z/n)):=by
  let m:=min 1 (firstEnergy z/n)
  let d:=damping b ρ
  have dp:0<d:=damping_pos bp ru
  have mn:0≤m:=by unfold m firstEnergy;positivity
  have ed:‖actual P n (z.1,0)‖≤exp (-(d*m)):=by
    rw [←neg_mul];exact actual_damping gap bp ru n _
  have pmt:=exp_payment _ (mul_nonneg dp.le mn)
  have e:0≤1-exp (-(d*m)):=sub_nonneg.mpr (exp_le_one_iff.mpr (by simp [mul_nonneg dp.le mn]))
  have low:=mul_le_of_le_one_right dp.le (show m≤1 from min_le_left ..)
  have t:d*m≤(1-exp (-(d*m)))*(1+d):=
    pmt.trans (mul_le_mul_of_nonneg_left (by linarith only [low]) e)
  refine (mixture_light P n z).trans (le_trans ?_ (Real.add_one_le_exp _))
  change _≤ -(d/(4*(1+d)))*m+1
  rw [neg_mul,div_mul_eq_mul_div,neg_add_eq_sub,le_sub_comm]
  rw [div_le_iff₀ (by positivity)]
  linarith only [t,mul_le_mul_of_nonneg_right ed (show 0≤1+d by positivity)]

#print axioms mixture_damping

end SelfNormalized.TwoRunBounds.Pop
end
