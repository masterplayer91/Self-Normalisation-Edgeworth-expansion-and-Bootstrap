import SelfNormalized.Section840SignedPattern
import SelfNormalized.Section840SignedMoving
import SelfNormalized.Section840SignedHermite
import SelfNormalized.Section840SignedResidual
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Section811 Calibration.Base
open WildOrthantGeometry (orthant gaussianOrthantMass)
open Calibration.Endpoints.Response (fit_dual)
open One.Refit (fit_contour fit_compensate)
variable {Y:ℝ} [NeZero n] [NeZero p]
/-- Relative probability bound. The reference orthant mass stays outside
the Fourier error, including at large block size and nonzero tilt. -/
theorem one_orthant [NeZero k]
    (data:dataClass P M κ U) (sc:Score P h L)
    (J:Fin k↪Fin p) (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    (q:Vec k) (ht:∀j,|q j|≤Y)
    (hs:∀θ:Vec k,energy θ≤contourSize k κ Y → Strip n J h θ s H T B c ∧
       Room n p k θ s (K*√(logSize n p)) B c L M ρ)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n)
    (bulk:26*k*logSize n p≤a*n) :
    let v:=jitterV n p k L ρ
    |retainedPlus n P J h H T s v q - tiltOrthant n P J A s h v q| ≤
      (8*priceOrtho n p k K E c L M a κ U Y ρ) *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  intro v
  let R:=blockPopulation P J
  let F:=R⁻¹
  let S:=Motion.cutoff n k L (slack ρ) (logSize n p)
  let C:=8*exp ((v:ℝ)*contourSize k κ Y/2)
  have kp:=NeZero.pos k
  have kn:0≤K:=(Nat.cast_nonneg k).trans ku
  obtain ⟨sn,su⟩:=slack_range rn rho
  obtain ⟨vp,tn,i,e⟩:=delta_integral kn ln mn en sn su ap bulk c
  have hv:v≠0:=by exact_mod_cast (show (0:ℝ)<(v:ℝ) from vp).ne'
  have win:=jitter_window ln su fit
  have cz:=costK_nn n p k kn en c ln mn
  have nn:0≤C * integralK n p k K E c L M a:=by
    unfold C integralK fitIntegral fitAbsorb fitRate;positivity
  have rs (i j) : R i j = R j i := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (y (J i)) (y (J j))
  have sp:=population_block_inverse_spectrum P data kp0 up J
  let Q := fun θ => bil (pop J P) θ θ - (v:ℝ) * energy θ
  have qeq (θ : Vec k) : WildOrthantGeometry.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have acm : Continuous (fitFactor A) := by unfold fitFactor;fun_prop
  let D:=fitDual P J A
  have dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0 :=
    fit_dual A R F fac sp.2.1
  have rep:=score_rep (n:=n) data sc D J s
  have gm:=retain_meas n J sc.meas H T
  unfold retainedPlus tiltOrthant priceOrtho geom
  rw [←mul_assoc (8:ℝ),←mul_assoc (8:ℝ)]
  refine smoothed_orthant_comparison (sample P n) (fitStd p)
    _ (measurable_const.indicator gm) ((integrable_const _).indicator gm) _ (movingEvent_meas n J s sc.meas)
    _ rep.meas rep.base (fitFactor A) acm.measurable hv R F rs
    sp.2.2.1 sp.2.1 (one_div_pos.mpr up) (one_div_nonneg.mpr kp0.le) up.le kp0
    (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2)
    (fun z=>(population_block_spectrum P data J z).2)
    (fun z=>(population_block_spectrum P data J z).1)
    q Y _ ht nn Q qeq (fun θ w=>moving_int P sc.meas (hs θ w).1)
    (fun θ _=>rep.factor_intg A θ)
    (fun _ ξ=>C*delta n p k K E c L M a v S ξ) ?_ ?_ ?_
  · intro θ he ξ
    obtain ⟨st,room⟩:=hs θ he
    simp_rw [fit_contour θ ξ]
    rw [moving_transform,score_transform data sc _ D A fac dual]
    refine (one_residual data sc st room kp0.le ln mn en ku ru bc cr kp km bp rn rho ap au ak ac
      win tn vp ξ).trans ?_
    have ht':=fit_compensate (q:=bil (pop J P) θ θ) v.2 he (show 0≤8*delta n p k K E c L M a v S ξ from
      mul_nonneg (by norm_num) (delta_nn n kn en ln mn c a _ _ ξ))
    refine ht'.trans_eq ?_
    unfold C Q contourSize energy;ring!
  · intro θ _
    simp only [mul_assoc C]
    exact i.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left e (by unfold C;positivity)

#print axioms one_orthant
end OrdinaryWildThreeHalves.EvenFit.Signed
