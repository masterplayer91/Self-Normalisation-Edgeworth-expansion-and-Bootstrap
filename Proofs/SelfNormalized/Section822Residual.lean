import SelfNormalized.Section822Curve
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

def delta (n p k:ℕ) (K E c L M a v S:ℝ) (ξ:EuclideanSpace ℝ (Fin k)) :=
  costK n p k K E c L M * Motion.major a v S n ξ / exp (-(2*π^2*v*‖ξ‖^2))

/-- Full frequency axis. In the exterior region the normalizer at the
real tilt suffices, and the smoothing factor pays the remaining tail. -/
theorem residual
    (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (room:Room n p k θ s (K*√(logSize n p)) B c L M ρ)
    (kn:0≤κ) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (kp:0<k) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (win:Motion.window k n p L b (slack ρ) S) (sn:0≤S) (vp:0<v)
    (ξ:EuclideanSpace ℝ (Fin k)) :
    ‖err P n θ (fitFreq ξ) J s h H T‖ ≤ exp (bil (pop J P) θ θ/2) *
      delta n p k K E c L M a v S ξ := by
  let F:=exp (-(2*π^2*v*‖ξ‖^2))
  let z:=costK n p k K E c L M
  have zn:0≤z:=costK_nn _ _ _ ((Nat.cast_nonneg _).trans ku) en _ ln mn
  have fn:0≤F:=exp_nonneg _
  let t:=fitFreq ξ
  rw [delta,←mul_div_assoc,le_div_iff₀ (exp_pos _)]
  by_cases ok:√(energy t)≤S
  · have ban:=band_of_window t bp ln win ok
    have est:=curve_bound data sc st room.real kn ln mn en ku ru bc t ap.le au ak
      (fun _ he=>screened data sc st room cr kp km bp rn rho t ban ac he)
    refine (mul_le_mul_of_nonneg_right est fn).trans ?_
    rw [mul_assoc,mul_assoc _ _ F]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zn) (exp_nonneg _)
    unfold Motion.major
    apply le_add_of_le_of_nonneg _ (by unfold fitGauss fitAbsorb;positivity)
    simp only [t,F,fitDelta,fit_energy,sq_sqrt (Nat.cast_nonneg n),le_refl]
  · have est:=curve_bound data sc st room.real kn ln mn en ku ru bc t
      le_rfl zero_le_one (by positivity : (0:ℝ)≤κ/2) (by
        intro ε he
        rw [screen,zero_mul,sub_zero]
        exact magnitude data sc st he room.real room.mgf t)
    rw [zero_mul,neg_zero,exp_zero,mul_one] at est
    refine (mul_le_mul_of_nonneg_right est fn).trans ?_
    rw [mul_assoc,mul_assoc _ _ F]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zn) (exp_nonneg _)
    unfold Motion.major
    exact le_add_of_nonneg_of_le (by unfold fitDelta;positivity)
      (high_tail vp ξ (lt_of_not_ge ok) sn)

end OrdinaryWildThreeHalves.EvenFit.Signed
