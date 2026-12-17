import SelfNormalized.Section838FouIntegral
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

/-- The population quadratic core, the first covariance variation, the
ordinary self-normalization skewness and the extra refitting term. -/
def refitResponse (a:Fin k→ℂ) (ν:ProbabilityMeasure ℝ) :=
  gaussian a t (pop J P) * (1 + quad a t (raw J x-pop J P) +
    (skewSum a t J x + extra P F J x r α a ν))

theorem sample_phase_le (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ):
    ‖Complex.exp (correction a t + ∑i,core (zRow a J x i) (dRow a t J x i))‖ ≤
      phasePrice P F J x t r α a ν :=by
  rw [Complex.exp_add,norm_mul,Complex.exp_sum,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _=>norm_nonneg _)
    (fun _ _=>le_max_right ..)) (norm_nonneg _)

/-- The damping argument for signed products, applied before multiplying
by the Taylor fee. This controls the empirical Gaussian transform itself. -/
theorem phase_damping (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (bn:0≤B) (hp:1≤H)
    (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (he:energy θ≤k*H^2)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16)
    (mm:Matches ν) (y:Vec k) :
    let a:=contour θ y

    phasePrice P F J x t r α a ν ≤
    chargeAt P F J x t r α θ ν*
      exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2)):=by
  intro a
  let b:=contour θ 0
  let f:=fun i=>mass ν (zRow a J x i) (dRow a t J x i)
    (quadCoeff P F x r α a i) (cubeCoeff P F x r α a i)
  let u:=fun i=>envelope ν (zRow b J x i) (dRow b t J x i)
    (quadCoeff P F x r α b i) (cubeCoeff P F x r α b i)
  have en (i:Fin n):envelope ν (zRow a J x i) (dRow a t J x i)
      (quadCoeff P F x r α a i) (cubeCoeff P F x r α a i) = u i:=by
    simp [a,b,u,envelope,amplitude,realTilt,zRow,dRow,contour,linearWave,quadraticWave,
      quadCoeff,cubeCoeff,Complex.re_sum,Complex.mul_re,Complex.mul_im,
      Complex.div_ofNat_re,←Complex.ofReal_pow]
  have d (i:Fin n) : f i≤u i*exp (-(friction c)*min 1 ((project (centeredDesign J x) y i)^2)):=by
    rw [←en,←proj_im J x θ y i]
    refine damped_mass wt gap _ _ _ _ ?_
    intro w hw
    dsimp only [a]
    rw [tilt_eq]
    exact rowTilt_cap P F J x t r α bn hp g tp ts θ th he rs i w hw
  have corr:‖Complex.exp (correction a t)‖=‖Complex.exp (correction b t)‖:=by
    simp [a,b,Complex.norm_exp,correction,contour,Complex.re_sum,Complex.mul_re,Complex.div_ofNat_re]
  change ‖Complex.exp (correction a t)‖*(∏i,f i)≤(‖Complex.exp (correction b t)‖*(∏i,u i))*_
  rw [corr,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have fn(i:Fin n):0≤f i:=(norm_nonneg _).trans (le_max_right ..)
  refine (prod_le_prod (fun i _=>fn i) (fun i _=>d i)).trans ?_
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun i _=>(envelope_pos ..).le)
  have eq:fitDecay (exp (-2)*c) κ=friction c*(κ/8):=by
    unfold fitDecay decay friction
    rw [←mul_assoc,←Real.exp_add]
    norm_num
  rw [eq,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (energy_cap g tp y) (by unfold friction;positivity)

end OrdinaryWildThreeHalves.EvenFit.One.Refit
