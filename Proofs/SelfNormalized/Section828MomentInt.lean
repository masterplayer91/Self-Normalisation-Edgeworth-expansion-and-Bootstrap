import SelfNormalized.Section828Base
import SelfNormalized.Section827PopMixJet
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p j k : ℕ} {M s t v : ℝ} {P : RowLaw p}

theorem double_int (P:RowLaw p) (n:ℕ) (z u:RankPlane p):
    let μ:Measure (Fin p→ℝ):=P
    Integrable (doubleArm n z u) μ ∧ Integrable (doubleRef n z u) μ:=by
  intro μ
  have hu:=mixArm_meas n u
  have hz:=mixArm_meas n z
  have hw:Measurable (rowWave n u):=by unfold rowWave lin quad rawFeature;fun_prop
  refine ⟨(integrable_const (1:ℝ)).mono' (hz.mul hw).aestronglyMeasurable ?_,
    (integrable_const (1:ℝ)).mono' (hz.mul hu).aestronglyMeasurable ?_⟩
  · filter_upwards with y
    rw [doubleArm,norm_mul,rowWave,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact mixArm_le ..
  · filter_upwards with y
    rw [doubleRef,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mixArm_le ..)).trans (mixArm_le ..)

variable [NeZero p]

theorem double_mark_int (hm:momentBound P 6 M) (n:ℕ) (z u:RankPlane p) (k:ℕ):
    let μ:Measure (Fin p→ℝ):=P
    Integrable (fun y=>doubleMark n z k y * doubleArm n z u y) μ ∧
    Integrable (fun y=>doubleMark n z k y * doubleRef n z u y) μ:=by
  intro μ
  let h:=fun y=>doubleMark n z k y * mixArm (lin n z y) (quad n z y)
  have hi:Integrable h μ:=by
    by_cases z0:k=0
    · simpa [h,doubleMark,z0] using mixArm_int P n z
    by_cases z1:k=1
    · simpa [h,doubleMark,z0,z1] using mixQuartic_int hm n z
    simpa [h,doubleMark,z0,z1] using mixCubic_int hm n z
  have hw:Measurable (rowWave n u):=by unfold rowWave lin quad rawFeature;fun_prop
  simp only [doubleArm,doubleRef,←mul_assoc]
  refine ⟨hi.norm.mono' (hi.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_,
    hi.norm.mono' (hi.aestronglyMeasurable.mul (mixArm_meas n u).aestronglyMeasurable) ?_⟩
  · filter_upwards with y
    rw [norm_mul,rowWave,Complex.norm_exp_ofReal_mul_I,mul_one]
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mixArm_le ..)

theorem dual_int_bound (hm:momentBound P 6 M) {A:ℝ} (an:0≤A) (hj:j≤6)
    {f:(Fin p→ℝ)→ℂ} (fi:Integrable f (P:Measure (Fin p→ℝ)))
    (bd:∀y,‖f y‖≤jetConstant*A*(rowAmp y/√(n:ℝ))^j):
    ‖∫y,f y ∂(P:Measure (Fin p→ℝ))‖≤mixBudget P*A/(√(n:ℝ))^j:=by
  have jt:0≤jetConstant:=zero_le_one.trans jet_one
  let c:=jetConstant*A/(√(n:ℝ))^j
  have cn:0≤c:=by unfold c;positivity
  have hi:=((six_amp_int P M hm).1.const_mul c)
  have b(y):‖f y‖≤c*rowAmp y^6:=by
    refine (bd y).trans ?_
    rw [div_pow,mul_div_assoc',←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (amp1 y) hj) cn
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono fi.norm hi b).trans_eq ?_)
  rw [integral_const_mul]
  unfold c mixBudget amp6
  ring

end SelfNormalized.TwoRunBounds.Pop
end
