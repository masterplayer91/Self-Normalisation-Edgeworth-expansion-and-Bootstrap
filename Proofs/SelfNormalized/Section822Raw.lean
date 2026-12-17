import SelfNormalized.Section822Shift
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

/-- Unsmoothed, sign-paired comparison at the strict observed crossing.
All exceptional terms shown here are deterministic. The actual input
uses a common shift from the same observations as the tangent. -/
theorem raw_orthant [NeZero k]
    (data:dataClass P M κ U) (sc:Score P h L)
    (J:Fin k↪Fin p) (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    {d:ℝ} (dn:0≤d) (sz:|s|+d≤Y) (sm:2*d≤(1+|s|)/2)
    (md:movement k κ U s d≤1)
    (hs:∀θ:Vec k,energy θ≤contourSize k κ Y → Strip n J h θ s H T B c ∧
       Room n p k θ s (K*√(logSize n p)) B c L M ρ)
    (kp0:0<κ) (up:0<U) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n)
    (bulk:26*k*logSize n p≤a*n) :
    |original n P J h H T s-reference P J s| ≤
      (3*priceOrtho n p k K E c L M a κ U Y ρ + 2*movement k κ U s d)*reference P J s +
        2*noiseCost k (jitterV n p k L ρ) d := by
  let v:=jitterV n p k L ρ
  let z:=priceOrtho n p k K E c L M a κ U Y ρ
  have vp:v≠0:=var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) ln (slack_range rn rho).2
  have f:=original_bracket n P J sc.meas H T s vp dn
  have g:=gaussian_bracket data kp0 up J A fac s vp dn
  have u:=reference_shift data kp0 up J dn sm md
  have zz:0≤z:=price_positive n p k ((Nat.cast_nonneg _).trans ku) en ln mn ap kp0 up _ _ _
  have h0:0≤reference P J s:=by rw [ref_eq data kp0 up J A fac];exact measureReal_nonneg
  have v1(t:ℝ)(h:|t-s|≤d):reference P J t≤3*reference P J s:=by
    linarith only [(abs_le.mp (u t (by linarith))).2,mul_le_mul_of_nonneg_right md h0]
  have v2(t:ℝ)(l:|t-s|≤d):|retainedOrthant n P J h H T s v (flatCut t) -
      normalOrthant A v (flatCut t)| ≤ z * reference P J t:=by
    have g0:|t|≤Y:=by
      rw [←sub_add_cancel t s];exact (abs_add_le ..).trans (by linarith)
    exact relative_orthant data sc J A fac _ (fun _=>g0) hs kp0 up ln mn en ku ru bc
      cr km bp rn rho ap au ak ac fit bulk
  rw [mul_comm (3:ℝ)]
  exact compare (f:=fun t=>retainedOrthant n P J h H T s v (flatCut t))
    (g:=fun t=>normalOrthant A v (flatCut t)) (r:=reference P J) f g v2 v1 u dn zz

end OrdinaryWildThreeHalves.EvenFit.Signed
