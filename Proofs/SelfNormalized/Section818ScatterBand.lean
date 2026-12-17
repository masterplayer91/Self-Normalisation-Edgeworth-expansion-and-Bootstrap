import SelfNormalized.Section818ScatterChar
import SelfNormalized.Section818ScatterLimit
import SelfNormalized.Section818ScatterMGInt
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

theorem tilt_wave (wt:weightClass ν B) (gap:ScalarGap ν c) (cp:0<c) (d:Vec n)
    (dp:1≤D) (ln:0≤L) (bn:0≤B) (sp:0<σ)
    (ts:|t|≤L*√D) (rs:|r|≤L*(D+1/σ)) (mx:∀i,|d i|≤A/√D)
    (q:(1:ℝ)/2≤∑i,d i^2) (four:(∑i,d i^4)≤σ^2) (u:ℝ):
    ‖charFun (((sample ν n).tilted (tiltF d t r)).map (stat d t)) u‖ ≤
      exp (-slope c (realBound A B L)*min (u^2) (1/(4*σ^2))):=by
  have sm:Measurable (stat d t):=by unfold stat U V;fun_prop
  have hi:Integrable (fun w=>exp (tiltF d t r w)) (sample ν n):=scatter_int wt d t r
  have a:=product_decay wt gap _ _ (cap_tilt d dp ln bn sp ts rs mx four u)
  have e i:(phase1 d t u i).im=u*d i:=by simp [phase1,waveArgument]
  simp only [e] at a
  have f:‖Complex.exp ((u:ℂ)*(t:ℂ)/2*Complex.I)‖=1:=by
    rw [Complex.norm_exp];simp [Complex.mul_re,Complex.div_ofNat_im]
  rw [transform_tilt _ _ _ sm,norm_div,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (integral_exp_pos hi),div_le_iff₀ (integral_exp_pos hi),
    phase_fact,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    f,mul_one,normalization ν d t r u]
  rw [mul_comm (exp (-slope .. * _)),mul_assoc]
  refine mul_le_mul_of_nonneg_left (a.trans ?_) (exp_nonneg _)
  have pos (i:Fin n):0≤mg ν (phase1 d t u i) (phase2 d t r u i):=
    integral_nonneg (fun _=>exp_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _=>pos i)
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonpos_left (plateau sp q four u)
    (neg_nonpos.mpr (by positivity))).trans_eq ?_
  unfold slope;ring

def stripSize (l:ℝ) :=
  exp (1/2) * ((√(2*π))⁻¹ * √(π/l) + 4/l)

theorem stripSize_pos {l:ℝ} (lp:0<l):0<stripSize l:=by unfold stripSize;positivity

theorem scatter_strip (wt:weightClass ν B) (gap:ScalarGap ν c) (cp:0<c) (d:Vec n)
    (dp:1≤D) (ln:0≤L) (bn:0≤B) (sp:0<σ)
    (ts:|t|≤L*√D) (rs:|r|≤L*(D+1/σ)) (mx:∀i,|d i|≤A/√D)
    (q:(1:ℝ)/2≤∑i,d i^2) (four:(∑i,d i^4)≤σ^2) (b:ℝ) (bp:0<b):
    ((sample ν n).tilted (tiltF d t r)).real {w| |stat d t w-t|≤b} ≤
      stripSize (slope c (realBound A B L))*(b+σ^2):=by
  let μ:=(sample ν n).tilted (tiltF d t r)
  haveI:IsProbabilityMeasure μ:=isProbabilityMeasure_tilted (scatter_int wt d t r)
  have sm:Measurable (stat d t):=by unfold stat U V;fun_prop
  letI:IsProbabilityMeasure (μ.map (stat d t)):=isProbabilityMeasure_map sm.aemeasurable
  let l:=slope c (realBound A B L)
  have lp:0<l:=slope_positive cp _
  have g:=SelfNormalized.WildFourier.interval_from_fourier_plateau
    (μ.map (stat d t)) lp (tilt_wave wt gap cp d dp ln bn sp ts rs mx q four) t b bp
  rw [map_measureReal_apply sm (measurableSet_le (by fun_prop) measurable_const)] at g
  refine g.trans ?_
  change _≤stripSize l*(b+σ^2)
  unfold stripSize
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  linarith only [exp_loss sp lp,
    show 0≤(√(2*π))⁻¹ *√(π/l)*σ^2 by positivity,show 0≤4/l*b by positivity]

end Scatter

end OrdinaryWildThreeHalves.EvenFit
