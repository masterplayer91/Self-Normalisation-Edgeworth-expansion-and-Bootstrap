import SelfNormalized.Section822Raw
import SelfNormalized.Section822Parameters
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

def step (n p k:ℕ) (L ρ:ℝ) : ℝ :=
  √(2*(jitterV n p k L ρ:ℝ)*((k:ℝ)+1)*logSize n p)

theorem noise_step [NeZero k] (ln:0≤L) (rn:0≤ρ) (ru:ρ<1):
    2*noiseCost k (jitterV n p k L ρ) (step n p k L ρ) =
      4*k*exp (-(((k:ℝ)+1)*logSize n p)) := by
  let v:=jitterV n p k L ρ
  have dn:=zero_lt_one.trans_le (logSize_ge_one n p)
  have vp:v≠0:=var_pos dn ln (slack_range rn ru).2
  have u:0<(jitterV n p k L ρ:ℝ):=NNReal.coe_pos.mpr (pos_of_ne_zero vp)
  unfold noiseCost step
  rw [sq_sqrt (by positivity),show -(2*(jitterV n p k L ρ:ℝ)*(k+1)*logSize n p) /
      (2*(jitterV n p k L ρ:ℝ)) = -(((k:ℝ)+1)*logSize n p) by field_simp;ring]
  ring

theorem intersection [NeZero k]
    (data:dataClass P M κ U) (sc:Score P h L)
    (J:Fin k↪Fin p) (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    (sz:|s|+step n p k L ρ≤Y) (sm:2*step n p k L ρ≤(1+|s|)/2)
    (md:movement k κ U s (step n p k L ρ)≤1)
    (q:Limits n p k s Y κ K H T B c L M ρ)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n)
    (bulk:26*k*logSize n p≤a*n) :
    |original n P J h H T s-reference P J s| ≤
      (3*priceOrtho n p k K E c L M a κ U Y ρ + 2*movement k κ U s (step n p k L ρ))*reference P J s +
        4*k*exp (-(((k:ℝ)+1)*logSize n p)) := by
  rw [←noise_step ln rn rho]
  exact raw_orthant data sc J A fac (sqrt_nonneg _) sz sm md (limits q J h)
    kp0 up ln mn en ku ru bc cr km bp rn rho ap au ak ac fit bulk

end OrdinaryWildThreeHalves.EvenFit.Signed
