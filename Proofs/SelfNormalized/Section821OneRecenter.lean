import SelfNormalized.Section821OneFull

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

def squareNoise (x:Rows n p) (j:Fin p) (w:Vec n):=∑i,(w i^2-1)*(x i j/n)
def squareAvg (w:Vec n):=(∑i,w i^2)/(n:ℝ)

theorem square_noise_estimate (wt:weightClass ν B) (x:Rows n p) (j:Fin p):
    Integrable (fun w=>squareNoise x j w ^2) (sample ν n) ∧
    (∫w,squareNoise x j w ^2 ∂sample ν n) ≤
    (B^2+1)^2*(∑i,(x i j/n)^2):=by
  let m:Fin n→Measure ℝ:=fun _=>ν
  let d i:=x i j/n
  let f:Fin n→ℝ→ℝ:=fun i y=>(y^2-1)*d i
  have fm i:Measurable (f i):=by unfold f;fun_prop
  have y2:Integrable (fun y:ℝ=>y^2) (ν:Measure ℝ):=
    (integrable_const (B^2)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
      (wt.2.2.mono fun y hy=>by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y),sq_abs]
          using pow_le_pow_left₀ (abs_nonneg y) hy 2)
  have fi i:Integrable (f i) (m i):=(y2.sub (integrable_const _)).mul_const _
  have f0 i:(∫y,f i y ∂m i)=0:=by
    unfold m f
    rw [integral_mul_const,integral_sub y2 (integrable_const _)]
    simp [wt.2.1]
  let v i:=(B^2+1)^2*(d i)^2
  have f2 i:∀ᵐ y ∂m i,‖f i y ^2‖≤v i:=by
    filter_upwards [wt.2.2] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h:y^2≤B^2:=by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
    have ys:(y^2-1)^2 ≤ (B^2+1)^2:=by
      rw [←sq_abs (y^2-1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by nlinarith,by linarith⟩) _
    unfold f;rw [mul_pow]
    exact mul_le_mul ys le_rfl (sq_nonneg _) (sq_nonneg _)
  have f2i i:Integrable (fun y=>f i y ^2) (m i):=(integrable_const (v i)).mono'
    ((fm i).pow_const 2).aestronglyMeasurable (f2 i)
  refine ⟨rq_sq_integrable ν f fm f2i,(pi_sq_sum_le m univ f fm fi f2i).trans ?_⟩
  simp only [f0,sum_const_zero,zero_pow (by decide:2≠0),add_zero]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (integral_mono_ae (f2i i) (integrable_const (v i))
    ((f2 i).mono fun y hy=>by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f i y))] using hy)).trans_eq
    (by simp [v,m,d])


def centerBill (x:Rows n p) (w:Vec n) (j:Fin p):=
  3*((av id x j)^2 + squareNoise x j w^2 + (av id x j)^2*squareAvg w)

open RefitGram

theorem avg_sq (wt:weightClass ν B) [NeZero n]:
    Integrable (@squareAvg n) (sample ν n) ∧ (∫w,squareAvg w ∂sample ν n)=1:=by
  have y2:Integrable (fun y:ℝ=>y^2) (ν:Measure ℝ):=
    (integrable_const (B^2)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
      (wt.2.2.mono fun y hy=>by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y),sq_abs]
          using pow_le_pow_left₀ (abs_nonneg y) hy 2)
  have f:Measurable (fun y:ℝ=>y^2):=by fun_prop
  have g(i:Fin n):Integrable (fun w:Vec n=>w i^2) (sample ν n):=
    ((sample_row_preserving ν i).integrable_comp f.aestronglyMeasurable).mpr y2
  have e(i:Fin n):(∫w:Vec n,w i^2 ∂sample ν n)=1:=by
    have h:=integral_map (μ:=sample ν n) (measurable_pi_apply i).aemeasurable f.aestronglyMeasurable
    rw [(sample_row_preserving ν i).map_eq] at h
    exact h.symm.trans wt.2.1
  refine ⟨(integrable_finset_sum _ (fun i _=>g i)).div_const _,?_⟩
  rw [show (∫w,squareAvg w ∂sample ν n)=(∫w:Vec n,(∑i,w i^2)/(n:ℝ) ∂sample ν n) from rfl,
    integral_div,integral_finset_sum _ (fun i _=>g i)]
  simp [e,NeZero.ne n]

def recenterCost (n:ℕ) (M B L a:ℝ):=
  3*(varianceCost n 1 L a + (B^2+1)^2/n*(varianceCost n M L a+2)+varianceCost n 1 L a)

theorem center_charge [NeZero n] {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (wt:weightClass ν B) {hi a:ℝ} (hp:0≤hi) (acap:|a| *hi≤L) (ℓ j:Fin p):
    Charge ((tiltedRows P n a hi ℓ).prod (sample ν n)) (fun z=>centerBill z.1 z.2 j)
      (recenterCost n M B L a):=by
  let μ:=tiltedRows P n a hi ℓ
  let g:=fun y:Vec p=>a*cut hi (y ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(y):|g y|≤L:=(abs_mul ..).trans_le
    ((mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap)
  haveI : IsProbabilityMeasure (tiltedRows P n a hi ℓ):=by
    rw [show tiltedRows P n a hi ℓ=sample (rowTilt P g gm cap) n from sample_tilt_eq P g gm cap n];infer_instance
  haveI : IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have cm:Charge μ (fun x=>(av id x j)^2) (varianceCost n 1 L a):=
    score_tilt P data hp acap ℓ univ (fun x=>x j) (measurable_pi_apply _) (sqint data _)
      (data.1 j).2.1.le (data.1 j).1
  have z:Charge (μ.prod (sample ν n)) (fun z=>(av id z.1 j)^2*squareAvg z.2)
      (varianceCost n 1 L a):=by
    refine charge_prod cm (by unfold av squareAvg;fun_prop)
      (fun _=>by unfold squareAvg;positivity) (fun x=>(avg_sq (n:=n) wt).1.const_mul ((av id x j)^2)) ?_
    intro x;dsimp only;rw [integral_const_mul,(avg_sq (n:=n) wt).2,mul_one]
  have g:=((gram_tilt (n:=n) data id hp acap ℓ j j).shift
    (by norm_num:(0:ℝ)≤2)).mul (show 0≤(B^2+1)^2/n by positivity)
  have v:Charge (μ.prod (sample ν n)) (fun z=>squareNoise z.1 j z.2^2)
      ((B^2+1)^2/n*(varianceCost n M L a+2)):=by
    refine charge_prod g (by unfold squareNoise;fun_prop) (fun _=>sq_nonneg _)
      (fun x=>(square_noise_estimate wt x j).1) ?_
    intro x
    refine (square_noise_estimate wt x j).2.trans ?_
    rw [pop_diag data id]
    have e:(∑i,(x i j/n)^2)=raw id x j j/n:=by
      simp only [raw,id_eq,←sq,div_pow,←sum_div];ring
    rw [e,←mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (raw id x j j-3/2)]) (by positivity)
  exact (((One.lift_charge (sample ν n) cm).add v).add z).mul (by norm_num:(0:ℝ)≤3)

end OrdinaryWildThreeHalves.EvenFit.One
