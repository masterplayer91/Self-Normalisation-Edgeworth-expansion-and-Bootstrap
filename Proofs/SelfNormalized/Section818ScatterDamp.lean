import SelfNormalized.Section818RealWindow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}
theorem damped_at (wgt:weightClass ν B) {c:ℝ} (gap:ScalarGap ν c) (z d:ℂ) (T:ℝ)
    (bd:∀w:ℝ,|w|≤B→|tilt z d w|≤T) :
    ‖tangentWildFactor ν z d‖ ≤ mg ν z d * exp (-(exp (-(2*T))*c)*min 1 (z.im^2)) := by
  let μ:Measure ℝ:=ν
  let h:=fun w=>exp (tilt z d w)
  let u:=cubicPhase z.im (-d.im) 0
  let f:=fun w=>Complex.exp ((u w:ℂ)*Complex.I)
  let q:=fun w=>((h w-exp (-T):ℝ):ℂ)*f w
  have fi:Integrable f μ:=by
    refine (integrable_const (1:ℝ)).mono'
      (show Measurable f by unfold f u cubicPhase;fun_prop).aestronglyMeasurable ?_
    filter_upwards with w;exact (Complex.norm_exp_ofReal_mul_I _).le
  have b:∀ᵐ w ∂μ, exp (-T)≤h w ∧ h w≤exp T:=wgt.2.2.mono fun w hw=>
    ⟨exp_le_exp.mpr (abs_le.mp (bd w hw)).1,exp_le_exp.mpr (abs_le.mp (bd w hw)).2⟩
  have hi:Integrable h μ:=(tilt_price wgt z d).1
  have hc:Integrable (fun w=>h w-exp (-T)) μ:=hi.sub (integrable_const _)
  have qb:∀ᵐ w ∂μ, ‖q w‖≤h w-exp (-T):=by
    filter_upwards [b] with w hw
    unfold q f
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw.1)]
  have qi:=hc.mono' (show Measurable q by unfold q f u h tilt cubicPhase;fun_prop).aestronglyMeasurable qb
  have ql:=norm_integral_le_of_norm_le hc qb
  haveI:IsProbabilityMeasure μ:=ν.2
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at ql
  have pt(w:ℝ):Complex.exp ((w:ℂ)*z-(w:ℂ)^2*d)=q w+(exp (-T):ℝ)*f w:=by
    unfold q;push_cast
    rw [sub_mul,sub_add_cancel]
    unfold h f u cubicPhase tilt
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    rw [←Complex.re_add_im (((w:ℂ)*z-(w:ℂ)^2*d))]
    congr 1 <;> simp [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im] <;> ring
  unfold tangentWildFactor
  simp_rw [pt]
  rw [integral_add qi (fi.const_mul _),integral_const_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have mg2:mg ν z d ≤ exp T:=by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono_ae hi (integrable_const (exp T)) (b.mono fun _ hw=>hw.2)
  have v:=gap z.im (-d.im)
  change c*min 1 (z.im^2)≤1-‖∫w,f w ∂μ‖ at v
  have m0:0≤mg ν z d:=integral_nonneg fun _=>exp_nonneg _
  have m1:mg ν z d*exp (-(2*T))≤exp (-T):=by
    refine (mul_le_mul_of_nonneg_right mg2 (exp_nonneg _)).trans_eq ?_
    rw [←exp_add];congr 1;ring
  change ‖∫w,q w ∂μ‖≤mg ν z d-exp (-T) at ql
  have v0:0≤1-‖∫w,f w ∂μ‖:=sub_nonneg.mpr (unit_int μ f (fun _=>(Complex.norm_exp_ofReal_mul_I _).le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) m0)
  linarith only [ql,mul_le_mul_of_nonneg_right m1 v0,
    mul_le_mul_of_nonneg_left v (mul_nonneg m0 (exp_nonneg (-(2*T))))]


theorem plateau {d:Vec n} (sp:0<σ) (q:(1:ℝ)/2≤∑i,d i^2)
    (four:(∑i,d i^4)≤σ^2) (u:ℝ) :
    min (u^2) (1/(4*σ^2)) / 4 ≤ ∑i,min 1 ((u*d i)^2) :=by
  let m:=min (u^2) (1/(4*σ^2))
  have mn:0≤m:=le_min (sq_nonneg _) (by positivity)
  have p i:m*d i^2-m^2*d i^4 ≤ min 1 ((u*d i)^2):=by
    apply le_min
    · linarith only [sq_nonneg (m*d i^2-1/2)]
    rw [mul_pow]
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _=>p i))
  rw [sum_sub_distrib,←mul_sum,←mul_sum]
  have bd:m*(4*σ^2)≤1:=(le_div_iff₀ (by positivity)).mp (min_le_right ..)
  change m/4≤_
  linarith only [mul_le_mul_of_nonneg_left q mn,
    mul_le_mul_of_nonneg_left four (sq_nonneg m),mul_le_mul_of_nonneg_left bd mn]

end Scatter

end OrdinaryWildThreeHalves.EvenFit
