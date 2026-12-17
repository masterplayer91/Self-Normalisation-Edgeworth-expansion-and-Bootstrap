import SelfNormalized.Section822Residual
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

def integralK (n p k:ℕ) (K E c L M a:ℝ) :=
  costK n p k K E c L M * (fitIntegral k a + 2*25^6)

theorem delta_integral [NeZero k] (kn:0≤K) (ln:0≤L) (mn:0≤M) (en:0≤E)
    (rn:0≤ρ) (ru:ρ<1) (ap:0<a) (bulk:26*k*logSize n p≤a*n) (c:ℝ) :
    let v:=Motion.jitter n k L ρ (logSize n p)
    let S:=Motion.cutoff n k L ρ (logSize n p)
    let g:=fun ξ:EuclideanSpace ℝ (Fin k)=>
      delta n p k K E c L M a v S ξ * exp (-(2*π^2*v*‖ξ‖^2))
    0<v ∧ 0≤S ∧ Integrable g ∧ (∫ξ,g ξ) ≤ integralK n p k K E c L M a := by
  intro v S g
  have kp:=NeZero.pos k
  have dp:=logSize_ge_one n p
  have dp':=zero_lt_one.trans_le dp
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have nd:log n≤logSize n p:=by
    have pl:=log_nonneg (by exact_mod_cast NeZero.pos p : (1:ℝ)≤p)
    unfold logSize;linarith
  have f:=jitter_floor (n:=n) (k:=k) dp ln rn ru nd
  have vp:0<v:=lt_of_lt_of_le (by unfold fitVariance;simp;positivity) f
  have tn:0≤S:=by unfold S Motion.cutoff;positivity
  have price:=Motion.price_le dp'.le kp f bulk (jitter_eq dp' ln ru).symm.le
  obtain ⟨i,e⟩:=major_integral ap vp S n k
  have eq:g = fun ξ=>costK n p k K E c L M * Motion.major a v S n ξ:=by
    funext ξ;unfold g delta;rw [div_mul_cancel₀ _ (exp_pos _).ne']
  rw [eq]
  refine ⟨vp,tn,i.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e.trans price) (costK_nn _ _ _ kn en c ln mn)

/-- The bound includes both tails of the frequency integral and is
uniform over all real tilts for which the deterministic size bounds hold. -/
theorem inversion_bound [NeZero k]
    (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (room:Room n p k θ s (K*√(logSize n p)) B c L M ρ)
    (kn:0≤κ) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (kp:0<k) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n)
    (bulk:26*k*logSize n p≤a*n) :
    let v:=Motion.jitter n k L (slack ρ) (logSize n p)
    let S:=Motion.cutoff n k L (slack ρ) (logSize n p)
    let g:=fun ξ:EuclideanSpace ℝ (Fin k)=>
      delta n p k K E c L M a v S ξ * exp (-(2*π^2*v*‖ξ‖^2))
    0<v ∧ Integrable g ∧ (∫ξ,g ξ) ≤ integralK n p k K E c L M a ∧
      ∀ξ,‖err P n θ (fitFreq ξ) J s h H T‖ ≤
        exp (bil (pop J P) θ θ/2)*delta n p k K E c L M a v S ξ := by
  obtain ⟨sn,su⟩:=slack_range rn rho
  obtain ⟨vp,tn,i,e⟩:=delta_integral ((Nat.cast_nonneg _).trans ku) ln mn en sn su ap bulk c
  exact ⟨vp,i,e,residual data sc st room kn ln mn en ku ru bc cr kp km bp rn rho ap au ak ac
    (jitter_window ln su fit) tn vp⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
