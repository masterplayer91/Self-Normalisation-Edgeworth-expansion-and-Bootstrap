import SelfNormalized.Section822Bennett
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {T w:ℝ}
def exceptional (n:ℕ) (h:Vec p→ℝ) (T s:ℝ) :=
  {x:Rows n p| (∀i,x i∈safe h T) ∧ s/2<motion h x}

theorem common_tail (sc:Score P h L) (tn:0≤T) (s:ℝ) (n:ℕ) (wn:0≤w) :
    (sample P n).real (exceptional n h T s) ≤
      exp ((n:ℝ)*(exp ((w*√(logSize n p)/n)*T)*(w*√(logSize n p)/n)^2*L)-w*(s/2)) := by
  let u:=w*√(logSize n p)/n
  have un:0≤u:=by unfold u;positivity
  let g:=kernel h T u
  let f:=fun x:Rows n p=>∏i,g (x i)
  let G:=exceptional n h T s
  have fm:Measurable f:=by
    have gm:Measurable g:=kernel_meas sc.meas _ _
    unfold f;fun_prop
  have gm:MeasurableSet G:=by
    unfold G exceptional
    change MeasurableSet ({x:Rows n p|∀i,x i∈safe h T} ∩ {x|s/2 < motion h x})
    rw [Set.setOf_forall]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun i=>(measurable_pi_apply i) (safe_meas sc.meas T)
    · exact measurableSet_lt measurable_const (motion_meas n sc.meas)
  have fn(x:Rows n p):0≤f x:=prod_nonneg fun i _=>(kernel_band h T un _).1
  have fi:Integrable f (sample P n):=by
    refine (integrable_const (exp (u*T)^n)).mono' fm.aestronglyMeasurable (ae_of_all _ fun x=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (fn x)]
    simpa only [f,prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (fun i _=>(kernel_band h T un (x i)).1)
        (fun i _=>(kernel_band h T un (x i)).2)
  have dom(x:Rows n p):G.indicator (fun _=>exp (w*(s/2))) x≤f x:=by
    by_cases l:x∈G
    · rw [Set.indicator_of_mem l]
      have eq:f x=exp (w*motion h x) := by
        unfold f g kernel
        rw [show w*motion h x=∑i,u*h (x i) by unfold u motion Motion.offset;rw [←mul_sum];ring,
          Real.exp_sum]
        exact prod_congr rfl fun i _=>Set.indicator_of_mem (l.1 i) _
      rw [eq]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left l.2.le wn)
    · rw [Set.indicator_of_not_mem l];exact fn x
  have h1:=integral_mono ((integrable_const _).indicator gm) fi dom
  rw [integral_indicator_const _ gm,smul_eq_mul] at h1
  let ms:∀_:Fin n,MeasureSpace (Vec p):=fun _=>⟨(P:Measure (Vec p))⟩
  have id:(∫x,f x ∂sample P n)= (∫y,g y ∂(P:Measure (Vec p)))^n := by
    have e:(∫x,f x ∂sample P n)=∏_i:Fin n,(∫y,g y ∂(P:Measure (Vec p))):=
      @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Vec p) (fun _=>g) ms
        (fun _=>inferInstanceAs (SigmaFinite (P:Measure (Vec p))))
    simpa only [prod_const,card_univ,Fintype.card_fin] using e
  rw [id] at h1
  rw [exp_sub,le_div_iff₀ (exp_pos _),exp_nat_mul]
  have gn:0≤∫y,g y ∂(P:Measure (Vec p)):=integral_nonneg fun y=>(kernel_band h T un y).1
  exact h1.trans (pow_le_pow_left₀ gn (one_kernel sc tn un) n)

end OrdinaryWildThreeHalves.EvenFit.Signed
