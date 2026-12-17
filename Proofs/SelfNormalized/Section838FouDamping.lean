import SelfNormalized.Section838FouGap
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
private theorem unit_int (μ:Measure ℝ) [IsProbabilityMeasure μ] (f:ℝ→ℂ) (h:∀x,‖f x‖≤1) :
    ‖∫x,f x ∂μ‖≤1:=by
  simpa using norm_integral_le_of_norm_le (integrable_const (μ:=μ) (1:ℝ)) (ae_of_all _ h)

/-- Uniform even when the two higher Fourier coefficients are arbitrarily
large. Only the real tilt has a size restriction. -/
theorem damp3 (wgt:weightClass ν B) (gap:Gap3 ν c)
    (a b l:ℝ) (r:ℝ→ℝ) (rm:Measurable r) (bd:∀w:ℝ,|w|≤B→|r w|≤3) :
    ‖∫w,(exp (r w):ℂ)*Complex.exp ((cubicPhase a b l w:ℂ)*Complex.I) ∂(ν:Measure ℝ)‖ ≤
    (∫w,exp (r w) ∂(ν:Measure ℝ))*exp (-(exp (-6)*c)*min 1 (a^2)):=by
  let μ:Measure ℝ:=ν
  let h:=fun w=>exp (r w)
  let u:=cubicPhase a b l
  let f:=fun w=>Complex.exp ((u w:ℂ)*Complex.I)
  let q:=fun w=>((h w-exp (-3):ℝ):ℂ)*f w
  have fi:Integrable f μ:=by
    refine (integrable_const (1:ℝ)).mono'
      (show Measurable f by unfold f u cubicPhase;fun_prop).aestronglyMeasurable ?_
    filter_upwards with w;exact (Complex.norm_exp_ofReal_mul_I _).le
  have bo:∀ᵐ w ∂μ, exp (-3)≤h w ∧ h w≤exp 3:=wgt.2.2.mono fun w hw=>
    ⟨exp_le_exp.mpr (abs_le.mp (bd w hw)).1,exp_le_exp.mpr (abs_le.mp (bd w hw)).2⟩
  have hi:Integrable h μ:=by
    refine (integrable_const (exp 3)).mono' (Real.continuous_exp.measurable.comp rm).aestronglyMeasurable ?_
    filter_upwards [bo] with w hw
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact hw.2
  have hc:Integrable (fun w=>h w-exp (-3)) μ:=hi.sub (integrable_const _)
  have qb:∀ᵐ w ∂μ, ‖q w‖≤h w-exp (-3):=by
    filter_upwards [bo] with w hw
    unfold q f
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw.1)]
  have qi:=hc.mono' (show Measurable q by unfold q f u h cubicPhase;fun_prop).aestronglyMeasurable qb
  have ql:=norm_integral_le_of_norm_le hc qb
  haveI:IsProbabilityMeasure μ:=ν.2
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at ql
  have pt(w:ℝ):(exp (r w):ℂ)*f w=q w+(exp (-3):ℝ)*f w:=by
    unfold q h;push_cast
    ring
  change ‖∫w,(exp (r w):ℂ)*f w ∂μ‖≤_
  simp_rw [pt]
  rw [integral_add qi (fi.const_mul _),integral_const_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have mg2:(∫w,h w ∂μ) ≤ exp 3:=by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono_ae hi (integrable_const (exp 3)) (bo.mono fun _ hw=>hw.2)
  have v:=gap a b l
  change c*min 1 (a^2)≤1-‖∫w,f w ∂μ‖ at v
  have m0:0≤(∫w,h w ∂μ):=integral_nonneg fun _=>exp_nonneg _
  have m1:(∫w,h w ∂μ)*exp (-6)≤exp (-3):=by
    refine (mul_le_mul_of_nonneg_right mg2 (exp_nonneg _)).trans_eq ?_
    rw [←exp_add];norm_num
  change ‖∫w,q w ∂μ‖≤(∫w,h w ∂μ)-exp (-3) at ql
  have v0:0≤1-‖∫w,f w ∂μ‖:=sub_nonneg.mpr (unit_int μ f (fun _=>(Complex.norm_exp_ofReal_mul_I _).le))
  change _ ≤ (∫w,h w ∂μ)*exp (-(exp (-6)*c)*min 1 (a^2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) m0)
  linarith only [ql,mul_le_mul_of_nonneg_right m1 v0,
    mul_le_mul_of_nonneg_left v (mul_nonneg m0 (exp_nonneg (-6)))]



/-- Rescaling along an arbitrary projection ray converts the geometry
hypothesis into a plateau out to infinite frequency. -/
theorem energy_cap {A:Rows n k} {I:Finset (Fin n)} {T:ℝ}
    (g:Geometry A I B T (κ/8)) (tp:0<T) (y:Vec k) :
    (κ/8)*min (energy y) (T^2)≤∑i,min 1 ((project A y i)^2):=by
  obtain ⟨b,hb,e⟩ : ∃b:ℝ,b^2≤1 ∧ b^2*energy y=min (energy y) (T^2):=by
    rcases le_total (energy y) (T^2) with l|l
    · exact ⟨1,by norm_num,by simp [min_eq_left l]⟩
    have sp:0<energy y:=lt_of_lt_of_le (by positivity) l
    exact ⟨√(T^2 / energy y), by rw [sq_sqrt (by positivity)]; exact (div_le_one sp).mpr l,
      by rw [sq_sqrt (by positivity),div_mul_cancel₀ _ sp.ne',min_eq_right l]⟩
  let z:Vec k:=fun j=>b*y j
  have ez:energy z=min (energy y) (T^2):=by
    rw [←e];simp only [energy,z,mul_pow,mul_sum]
  have pj (i:Fin n):project A z i=b*project A y i:=by
    simp only [project,z,mul_sum,mul_left_comm]
  rw [←ez]
  refine (g.2 z).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _=>le_min zero_le_one (sq_nonneg _))))
  intro i hi
  refine le_min (g.1 z (ez.trans_le (min_le_right ..)) i hi).2 ?_
  rw [pj,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hb
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
