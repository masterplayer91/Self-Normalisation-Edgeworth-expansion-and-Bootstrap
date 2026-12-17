import SelfNormalized.Section828Fast
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
variable {ι:Type} [Fintype ι] {Z:X→ℂ} {Y:X→(ι→ℝ)}
  {f k:(ι→ℝ)→ℂ} {K:(ι→ℝ)→ℝ} {C A:ℝ}

theorem kernel_eval (mass:(∫v,K v)=1) (kn:∀v,0≤K v) (y:ι→ℝ):
    Integrable (fun v=>K (y-v)) volume ∧ (∫v,K (y-v))=1:=by
  have h: (∫v,K (y-v))=1:=(integral_sub_left_eq_self K volume y).trans mass
  refine ⟨?_,h⟩
  by_contra z
  rw [integral_undef z] at h
  norm_num at h

theorem mollify_close (mass:(∫v,K v)=1) (ki:Integrable K volume) (kn:∀v,0≤K v)
    (bn:0≤B) (ln:0≤L) (fm:Measurable f) (fb:∀v,‖f v‖≤B)
    (lip:∀v w,‖f v-f w‖≤L*‖v-w‖)
    (tail:(∫v in {v:ι→ℝ|1/(m:ℝ)^2≤‖v‖},K v)≤C/(m:ℝ)^2) (y:ι→ℝ):
    ‖f y-(∫v,(K (y-v):ℂ)*f v)‖≤(L+2*B*C)/(m:ℝ)^2:=by
  let S: Set (ι→ℝ):={v|1/(m:ℝ)^2≤‖v‖}
  have sm:MeasurableSet S:=measurableSet_le measurable_const measurable_id.norm
  have ii:Integrable (fun v=>(K v:ℂ)*f (y-v)) volume:=by
    refine (ki.mul_const B).mono' (ki.ofReal.aestronglyMeasurable.mul
      (fm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kn v)]
    exact mul_le_mul_of_nonneg_left (fb _) (kn _)
  have e:(∫v,(K (y-v):ℂ)*f v)=(∫v,(K v:ℂ)*f (y-v)):=by
    simpa using integral_sub_left_eq_self (fun v=>(K v:ℂ)*f (y-v)) volume y
  have j:Integrable (fun v=>(K v:ℂ)*f y) volume:=ki.ofReal.mul_const _
  have w:(∫v,(K v:ℂ)*f y)=f y:=by
    rw [integral_mul_const,integral_complex_ofReal,mass,Complex.ofReal_one,one_mul]
  have a:=ki.const_mul (L/(m:ℝ)^2)
  have b:=(ki.indicator sm).const_mul (2*B)
  rw [e,←w,←integral_sub j ii]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (j.sub ii).norm (a.add b) ?_).trans ?_)
  · intro v
    change ‖(K v:ℂ)*f y-(K v:ℂ)*f (y-v)‖≤L/(m:ℝ)^2*K v+2*B*S.indicator K v
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kn _)]
    by_cases hv:v∈S
    · rw [indicator_of_mem hv]
      have z:‖f y-f (y-v)‖≤2*B:=(norm_sub_le ..).trans ((add_le_add (fb _) (fb _)).trans_eq (two_mul _).symm)
      exact (mul_le_mul_of_nonneg_left z (kn _)).trans ((le_of_eq (mul_comm ..)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (kn _))))
    rw [indicator_of_not_mem hv,mul_zero,add_zero,mul_comm]
    have z:=lip y (y-v)
    rw [sub_sub_cancel] at z
    exact mul_le_mul_of_nonneg_right (z.trans ((mul_le_mul_of_nonneg_left
      (le_of_not_ge (show ¬ 1/(m:ℝ)^2≤‖v‖ from hv)) ln).trans_eq (by ring))) (kn v)
  · simp only [Pi.add_apply]
    rw [integral_add a b,integral_const_mul,integral_const_mul,integral_indicator sm,mass]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left tail (by positivity:0≤2*B))).trans_eq (by ring)

end SelfNormalized.TwoRunBounds.Pop
end
