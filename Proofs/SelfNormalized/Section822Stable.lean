import SelfNormalized.Section822Draw
import SelfNormalized.Section822Coeff
import SelfNormalized.Section822Dimension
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

def blockConstant (k:ℕ) (K E c L M a κ U W ρ:ℝ) :=
    3*multiplier k K E c L M a κ U + motionFee k κ U W L ρ

/-- Explicit local strict-orthant estimate. There are no remaining
transform, integrability or comparison assumptions. All size
restrictions in the statement are deterministic inequalities. -/
theorem stable_intersection [NeZero k] {r:ℝ}
    (data:dataClass P M κ U) (sc:Score P h L)
    (J:Fin k↪Fin p) (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    (sz:|s|+step n p k L ρ≤Y) (sm:2*step n p k L ρ≤(1+|s|)/2)
    (md:movement k κ U s (step n p k L ρ)≤1)
    (q:Limits n p k s Y κ K H (ceiling n p r) B c L M ρ)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n)
    (bulk:26*k*logSize n p≤a*n)
    (tiltCap:(jitterV n p k L ρ:ℝ)*contourSize k κ Y ≤ 2)
    (wn:0≤W) (sh:|s|≤W*√(logSize n p))
    (cn:0≤r) (un:0≤u) (sz':4≤u*s)
    (price:(k+1)*exp (u*(k+1)*r)*u^2*(rate n p)^2*L≤logSize n p) :

    |stable n P J h H (ceiling n p r) s-reference P J s| ≤
      blockConstant k K E c L M a κ U W ρ *
        (logSize n p^3/n)*reference P J s +
      (4*k+1)*exp (-(((k:ℝ)+1)*logSize n p)) := by
  have x:=intersection data sc J A fac sz sm md q kp0 up ln mn en ku ru bc cr km
    bp rn rho ap au ak ac fit bulk
  have z:=(stable_compare n P J sc.meas H (ceiling n p r) s).trans
    (common_rate sc k cn un sz' price)
  have t:=multiplier_bound ((Nat.cast_nonneg _).trans ku) en ln mn ap up c tiltCap
  have y:=motion_bound k kp0 U L ρ wn sh
  have f:0≤reference P J s:=by rw [ref_eq data kp0 up J A fac];exact measureReal_nonneg
  rw [←rate_squared]
  refine (abs_sub_le _ (original n P J h H (ceiling n p r) s) _).trans ?_
  unfold blockConstant
  linarith only [x,z,mul_le_mul_of_nonneg_right t f,mul_le_mul_of_nonneg_right y f]

end OrdinaryWildThreeHalves.EvenFit.Signed
