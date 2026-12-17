import SelfNormalized.Section822Row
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

variable {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
variable {w f:α→ℝ} {v:ℝ}

def oscillate (w f:α→ℝ) (r:ℝ) (x:α) :=
  (w x:ℂ)*Complex.exp ((↑(r*f x):ℂ)*Complex.I)

theorem normalize (wm:Measurable w) (wn:∀x,0≤w x) (wi:Integrable w μ)
    (wp:0<∫x,w x ∂μ) (fm:Measurable f) :
    ∃ν:ProbabilityMeasure ℝ,∀r:ℝ,
    (∫x,oscillate w f r x ∂μ) = ((∫x,w x ∂μ : ℝ):ℂ)*chf (ν:Measure ℝ) r := by
  let m:=∫x,w x ∂μ
  let l:=fun x=> w x/m
  have ln(x):0≤l x:=div_nonneg (wn x) wp.le
  have lm:Measurable l:=wm.div_const _
  let Q := μ.withDensity fun x=>ENNReal.ofReal (l x)
  haveI:IsProbabilityMeasure Q:=by
    constructor
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ←ofReal_integral_eq_lintegral_ofReal (wi.div_const m) (ae_of_all _ ln)]
    unfold m;rw [integral_div,div_self wp.ne',ENNReal.ofReal_one]
  refine ⟨⟨Q.map f,isProbabilityMeasure_map fm.aemeasurable⟩,fun r=>?_⟩
  have q:Measurable (fun t:ℝ=>Complex.exp (↑(r*t)*Complex.I)):=by fun_prop
  change _= (m:ℂ)*chf (Q.map f) r
  rw [chf,integral_map fm.aemeasurable q.aestronglyMeasurable]
  unfold Q
  rw [integral_withDensity_eq_integral_toReal_smul lm.ennreal_ofReal
    (ae_of_all μ (fun _=>ENNReal.ofReal_lt_top)),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x=>?_ )
  dsimp only
  rw [ENNReal.toReal_ofReal (ln x),Complex.real_smul]
  unfold oscillate l
  rw [Complex.ofReal_div]
  have m0:(m:ℂ)≠0:=Complex.ofReal_ne_zero.mpr wp.ne'
  field_simp

theorem perturb_weight (wm:Measurable w) (wi:Integrable w μ) (fm:Measurable f)
    (small:(∫x,|w x-1| ∂μ)≤v) (r:ℝ) :
    ‖(∫x,oscillate w f r x ∂μ) - chf (μ.map f) r‖ ≤ v := by
  let e:=fun x=>Complex.exp (↑(r*f x)*Complex.I)
  have q:Measurable (fun t:ℝ=>Complex.exp (↑(r*t)*Complex.I)):=by fun_prop
  have em:Measurable e:=q.comp fm
  have ei:Integrable e μ:= (integrable_const (1:ℝ)).mono' em.aestronglyMeasurable
    (ae_of_all _ fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
  have oi:Integrable (oscillate w f r) μ := by
    refine wi.abs.mono' (show AEStronglyMeasurable (oscillate w f r) μ by apply Measurable.aestronglyMeasurable;unfold oscillate;fun_prop) (ae_of_all _ fun x=>?_ )
    rw [oscillate,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [chf,integral_map fm.aemeasurable q.aestronglyMeasurable,←integral_sub oi ei]
  refine (norm_integral_le_of_norm_le (wi.sub (integrable_const 1)).abs
    (ae_of_all _ fun x=>?_ )).trans small
  change ‖(w x:ℂ)*e x-e x‖≤|w x-1|
  rw [←sub_one_mul,norm_mul,show ‖e x‖=1 from Complex.norm_exp_ofReal_mul_I _,
    mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

end OrdinaryWildThreeHalves.EvenFit.Signed
