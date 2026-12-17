import SelfNormalized.Section818SingletonDef
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
set_option maxHeartbeats 1400000
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
variable {n p k : ℕ} {M κ U Q L z s t D : ℝ} {P:ProbabilityMeasure (Vec p)}
  {A:Matrix (Fin p) (Fin p) ℝ}

theorem single_normal (data:dataClass P M κ U)
    (fac:∀i j,(∑ b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (j:Fin p) (s:ℝ) : upperIntersection A {j} s=normalTail s:=by
  let X:=WildCountSupport.PopulationAssembly.correlatedObservation A
  let μ:=WildCountSupport.PopulationAssembly.standardArray p
  have xm:Measurable X:=by unfold X WildCountSupport.PopulationAssembly.correlatedObservation;fun_prop
  have diag (i):(A*A.transpose) i i=1:=by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      (fac i i).trans ((gaussian_class_from_data P data).1 i).2
  have marg:μ.map (fun g=>X g j)=gaussianReal 0 1:=by
    have m:=WildCountSupport.ProjectedSandwich.factorLaw_marginal A diag j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j)
      (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at m
    exact m
  have h:exceed X {j} s=(fun g=>X g j) ⁻¹' Ioi s:=by ext g;simp [exceed]
  change μ.real (exceed X {j} s)=(gaussianReal 0 1).real (Ioi s)
  rw [h,←marg,map_measureReal_apply (show Measurable (fun g=>X g j) from
    (measurable_pi_apply j).comp xm) measurableSet_Ioi]

theorem weight_one (data:dataClass P M κ U)
    (fac:∀i j,(∑ b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (j:Fin p) (s z:ℝ) :
    weight A s z {j} = (2*z)*normalTail s := by
  have eq (b:Orient p) : upperIntersection (factor b A) {j} s=normalTail s :=
    single_normal (rotated b P data) (factor_ok b fac) j s
  simp only [weight,Finset.card_singleton,pow_one,eq,avg_const]

def tailPrice (L:ℝ) := exp 1 / normalTailConstant * (2+|L|)^2
theorem tailPrice_nn (L:ℝ) : 0≤tailPrice L:=by
  have := normalTailConstant_pos;unfold tailPrice;positivity

theorem near_price (dh:1≤D) (sn:0≤s) (tn:0≤t)
    (near:|min s t-s| *(1+|s|)≤1) (tu:t≤L*√D) :
    exp (-t^2/2)*(1+t) ≤ tailPrice L * D * normalTail s := by
  have cn:=normalTailConstant_pos
  have dn:=zero_le_one.trans dh
  have cp:=one_le_sqrt.mpr dh
  have q : s≤t+1 ∧ -t^2/2 ≤ 1 + -s^2/2 := by
    rcases le_total s t with st|st
    · exact ⟨by linarith,by linarith [pow_le_pow_left₀ sn st 2]⟩
    rw [min_eq_right st, abs_of_nonpos (sub_nonpos.mpr st),abs_of_nonneg sn] at near
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr st) sn, sq_nonneg (s-t)]
  have y : t ≤ |L| *√D := tu.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (sqrt_nonneg _))
  have lo : (1+s)*(1+t) ≤ (2+|L|)^2*D := by
    have e : 1+s ≤ (2+|L|)*√D := by linarith only [cp,y,q.1]
    have f : 1+t ≤ (2+|L|)*√D := by linarith only [cp,y]
    exact (mul_le_mul e f (by positivity) (by positivity)).trans_eq
      (by rw [←sq,mul_pow,sq_sqrt dn])
  have tail := (div_le_iff₀ (show 0<1+s by linarith)).mp (normal_tail_lower sn)
  have ga : exp (-s^2/2) ≤ normalTail s*(1+s) / normalTailConstant :=
    (le_div_iff₀ cn).mpr ((mul_comm ..).le.trans tail)
  have z := exp_le_exp.mpr q.2
  rw [exp_add] at z
  have nn : 0 ≤ normalTail s := measureReal_nonneg
  calc
    _ ≤ exp 1 * (normalTail s*(1+s) / normalTailConstant)*(1+t) :=
      mul_le_mul_of_nonneg_right (z.trans (mul_le_mul_of_nonneg_left ga (exp_nonneg _))) (by positivity)
    _ = exp 1 / normalTailConstant*normalTail s*((1+s)*(1+t)) := by ring
    _ ≤ exp 1 / normalTailConstant*normalTail s*((2+|L|)^2*D) :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    _ = _ := by unfold tailPrice;ring

end OrdinaryWildThreeHalves.EvenFit.Scatter
