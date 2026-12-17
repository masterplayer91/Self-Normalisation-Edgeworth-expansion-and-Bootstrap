import SelfNormalized.Section822OrthoDefs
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
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

variable {K E v S:ℝ} [NeZero n] [NeZero p]
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}

/-- Relative probability bound. The reference orthant mass stays outside
the Fourier error, including at large block size and nonzero tilt. -/
theorem relative_orthant [NeZero k]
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
    |retainedOrthant n P J h H T s v q - normalOrthant A v q| ≤
      priceOrtho n p k K E c L M a κ U Y ρ *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  intro v
  let R:=blockPopulation P J
  let F:=R⁻¹
  let S:=Motion.cutoff n k L (slack ρ) (logSize n p)
  let C:=exp ((v:ℝ)*contourSize k κ Y/2)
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
  have qeq (θ : Vec k) : SelfNormalized.GaussianOrthant.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have acm : Continuous (fitFactor A) := by unfold fitFactor;fun_prop
  have si:Integrable (share J h H T) (bothRows P n):=
    (integrable_const (1/2:ℝ)).mono' (share_meas _ J sc.meas H T).aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs];exact share_le ..)
  unfold retainedOrthant normalOrthant priceOrtho geom
  refine smoothed_orthant_comparison (bothRows P n) (fitStd p)
    (share J h H T) (share_meas n J sc.meas H T) si _ (trial_meas J s (motion_meas n sc.meas))
    (fun _=>1) measurable_const (integrable_const _) (fitFactor A) acm.measurable hv R F rs
    sp.2.2.1 sp.2.1 (one_div_pos.mpr up) (one_div_nonneg.mpr kp0.le) up.le kp0
    (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2)
    (fun z=>(population_block_spectrum P data J z).2)
    (fun z=>(population_block_spectrum P data J z).1)
    q Y _ ht nn Q qeq (fun θ w=>paired_int P sc.meas (hs θ w).1)
    (fun θ _=>(fit_unit p).factor_intg A θ)
    (fun _ ξ=>C*delta n p k K E c L M a v S ξ) ?_ ?_ ?_
  · intro θ he ξ
    obtain ⟨st,room⟩:=hs θ he
    simp_rw [fit_contour θ ξ]
    rw [difference P sc.meas st (fitFreq ξ) A fac]
    refine (residual data sc st room kp0.le ln mn en ku ru bc cr kp km bp rn rho ap au ak ac
      win tn vp ξ).trans ?_
    exact fit_compensate v.2 he (delta_nn n kn en ln mn c a _ _ ξ)
  · intro θ _
    simp only [mul_assoc C]
    exact i.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left e (exp_nonneg _)

end OrdinaryWildThreeHalves.EvenFit.Signed
