import TiltedHalf
import ScalarGaussianTail
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.TiltedHalf
open Experiments Specification CutProjection
set_option maxHeartbeats 950000
theorem characteristic {p m : ℕ} (P : RowLaw p) (j : Fin p)
    {q M τ b ρ₀ ρ h : ℝ} (hm : 0<m) (mom : momentBound P q M) (hq : 2≤q) (ht : 0<τ)
    (hb : 0<b) (hρ₀ : 0≤ρ₀) (hρ0 : 0≤ρ) (hρ : ρ<1) (gap : projectedGap P 1 b ρ₀) (hh : 0<h)
    (a t:ℝ)
    (budget : ρ₀+2*exp (2*exponentBound {j} τ (fun _=>h*a) (fun _=> -(h^2)*a*t/2))*
        firstMomentBound {j} M (fun _=>h*a) (fun _=> -(h^2)*a*t/2)+2*(M/τ^q)≤ρ) :
    let μ := (P:Measure (Vec p))
    let θ := cutPhase {j} τ (fun _=>h*a) (fun _=> -(h^2)*a*t/2)
    let ν := μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ θ y))
    let μm := Measure.pi (fun _ : Fin m=>ν)
    let F := fun y : Fin m→Vec p => ∑ i,cutPhase {j} τ (fun _=>h) (fun _=> -(h^2)*t/2) (y i)
    let N := b^2/h^2
    let c := (m:ℝ)*((1-ρ^2)/8)/N
    ∀v:ℝ, ‖charFun (μm.map F) v‖≤exp (-c*min (v^2) N) := by
  intro μ θ ν μm F N c
  have mt := cutPhase_measurable {j} τ (fun _ : Fin p=>h*a) (fun _=> -(h^2)*a*t/2)
  have bt := cutPhase_bounded {j} ht.le (fun _ : Fin p=>h*a) (fun _=> -(h^2)*a*t/2)
  have bd : 0 ≤ exponentBound {j} τ (fun _ : Fin p=>h*a) (fun _=> -(h^2)*a*t/2) := by
    simp only [exponentBound, Finset.sum_singleton];positivity
  letI : IsProbabilityMeasure ν := (normalized_tilt μ θ mt _ bd bt).2.2.2.1
  letI : ∀ _ : Fin m, IsProbabilityMeasure ν := fun _ => inferInstance
  letI : IsProbabilityMeasure μm := Measure.pi.instIsProbabilityMeasure (fun _ : Fin m => ν)
  have fm : Measurable F := Finset.measurable_sum _ fun i _ => (cutPhase_measurable ..).comp (measurable_pi_apply i)
  let η := μm.map F
  letI : IsProbabilityMeasure η := isProbabilityMeasure_map fm.aemeasurable
  have Np : 0<N := by dsimp [N];positivity
  have c0 : 0<c := by dsimp [c];apply div_pos _ Np;apply mul_pos (by exact_mod_cast hm);apply div_pos _ (by norm_num);nlinarith [mul_pos (sub_pos.mpr hρ) (by linarith : 0<1+ρ)]
  have damp (v : ℝ) : ‖charFun η v‖ ≤ exp (-c*min (v^2) N) := by
    by_cases vz : v=0
    · simp [vz,min_eq_left Np.le]
    have hv : 0 < |v*h| := abs_pos.mpr (mul_ne_zero vz hh.ne')
    have fr : |v*h|^2≤∑ i∈({j} : Finset (Fin p)), (((fun _ : Fin p=>v*h) i)^2+((fun _ : Fin p=>v*(-(h^2)*t/2)) i)^2) := by
      simp only [Finset.sum_singleton,sq_abs];nlinarith [sq_nonneg (v*(-(h^2)*t/2))]
    have row := truncated_tilted_projection (n:=m) P {j} (Finset.singleton_nonempty _) (by simp) mom hq ht hb hρ₀ hρ gap
      (fun _=>h*a) (fun _=> -(h^2)*a*t/2) (fun _=>v*h) (fun _=>v*(-(h^2)*t/2)) |v*h| hv fr (by simpa using budget)
    change ‖SelfNormalized.Cramer.phi μm (fun y => ∑ i,cutPhase {j} τ (fun _=>v*h) (fun _=>v*(-(h^2)*t/2)) (y i))‖ ≤ _ at row
    have eq : charFun η v = SelfNormalized.Cramer.phi μm (fun y => ∑ i,cutPhase {j} τ (fun _=>v*h) (fun _=>v*(-(h^2)*t/2)) (y i)) := by
      rw [charFun_apply_real,integral_map fm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
      unfold SelfNormalized.Cramer.phi;apply integral_congr_ae;apply ae_of_all;intro y
      apply congrArg Complex.exp
      dsimp only [F];simp only [cutPhase,Finset.sum_singleton]
      push_cast;rw [Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro i _;ring
    rw [eq];apply row.trans_eq
    apply congrArg exp
    change -(m:ℝ)*((1-ρ^2)/8)*min 1 (|v*h|^2/b^2) = -c*min (v^2) N
    rw [sq_abs];have id : (v*h)^2/b^2=v^2/N := by dsimp [N];field_simp;ring
    rw [id];dsimp only [c];rw [show min 1 (v^2/N)=(min (v^2) N)/N by rw [←min_div_div_right Np.le,div_self Np.ne',min_comm]];ring
  exact damp
end SelfNormalized.TiltedHalf
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ProjectionDisk OperatorCylinder EndpointVariance
theorem single_row_restore {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f:Ω→ℝ) (fm:Measurable f) (a v K:ℝ) (K0:0≤K) (bd:∀x,|a*f x|≤K) :
    let θ:=fun x=>a*f x
    let Z:=∫x,exp (θ x) ∂μ
    let ν:=μ.withDensity (fun x=>ENNReal.ofReal (likelihood μ θ x))
    (∫x,Complex.exp (((a:ℂ)+(v:ℂ)*Complex.I)*(f x:ℂ)) ∂μ) =
     (Z:ℂ)*∫x, Complex.exp (((v*f x:ℝ):ℂ)*Complex.I) ∂ν :=by
  intro θ Z ν
  have tm:Measurable θ:=measurable_const.mul fm
  have pos:0<Z:=by
    apply (Real.exp_pos (-K)).trans_le
    have int:Integrable (fun x=>exp (θ x)) μ:=(integrable_const (μ:=μ) (exp K)).mono' tm.exp.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (bd x)).2)
    simpa [Z] using integral_mono (integrable_const (μ:=μ) (exp (-K))) int (fun x=>exp_le_exp.mpr (abs_le.mp (bd x)).1)
  have pn:=normalized_tilt μ θ tm K K0 bd
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul pn.1.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
      ←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x
  rw [ENNReal.toReal_ofReal (pn.2.2.1 x),Complex.real_smul,likelihood,Complex.ofReal_div,←mul_assoc,show (∫x,exp (θ x) ∂μ)=Z from rfl,
    mul_div_cancel₀ _ (by exact_mod_cast pos.ne' :(Z:ℂ)≠0),Complex.ofReal_exp,←Complex.exp_add]
  congr 1;dsimp [θ];push_cast;ring

theorem iid_characteristic_power {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (n:ℕ) (f:Ω→ℝ) (fm:Measurable f) (v:ℝ):
    let μ:=Measure.pi (fun _:Fin n=>ν)
    let s:=fun x:Fin n→Ω=>∑i,f (x i)
    charFun (μ.map s) v=(∫ x,Complex.exp (((v*f x:ℝ):ℂ)*Complex.I) ∂ν)^n:=by
  intro μ s
  have sm:Measurable s:=Finset.measurable_sum _ fun i _=>fm.comp (measurable_pi_apply i)
  rw [charFun_apply_real,integral_map sm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
  let phase:=fun x=>Complex.exp (((v*f x:ℝ):ℂ)*Complex.I)
  have e (x:Fin n→Ω):Complex.exp ((v:ℂ)*(s x:ℂ)*Complex.I)=∏i,phase (x i):=by
    dsimp [s,phase];rw [Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum];simp
  simp_rw [e]
  let ms:=fun _:Fin n=>(⟨ν⟩:MeasureSpace Ω)
  have factor:=@MeasureTheory.integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>Ω) (fun _=>phase) ms
      (fun _=>inferInstanceAs (SigmaFinite ν))
  simpa [μ,ms,phase] using factor
end SelfNormalized.ScalarTangent
