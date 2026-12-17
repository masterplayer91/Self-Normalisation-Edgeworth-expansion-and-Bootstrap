import SelfNormalized.Section822Grow
import SelfNormalized.Section822Fees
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

def costK (n p k:ℕ) (K E c L M:ℝ) :=
  exp 1 * leading c (2*K) E (Motion.price k L M) * (rate n p)^2

theorem costK_nn (n p k:ℕ) (kn:0≤K) (en:0≤E) (c:ℝ) (ln:0≤L) (mn:0≤M) :
    0≤costK n p k K E c L M := by
  have q:=leading_nn (show 0≤2*K by positivity) en
    (show 0≤Motion.price k L M by unfold Motion.price;positivity) c
  unfold costK;positivity

theorem curve_bound (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (w:Scale (contour θ 0) s (logSize n p) (K*√(logSize n p)))
    (kn:0≤κ) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2) (t:Vec k)
    (an:0≤a) (au:a≤1) (ak:a≤κ/2)
    (bd:∀ε:ℝ, ε^2=1 → ‖valAt P n θ t J s h H T ε‖ ≤ screen P n θ t J a) :
    ‖err P n θ t J s h H T‖ ≤ exp (bil (pop J P) θ θ / 2) *
      (costK n p k K E c L M*((1+energy t)^6*exp (-(a*min (n:ℝ) (energy t))))) := by
  have ks:0≤K:=le_trans (Nat.cast_nonneg _) ku
  have du:1≤√(logSize n p):=one_le_sqrt.mpr (logSize_ge_one n p)
  have et:=e_non t
  have rn:0≤Motion.price k L M:=by unfold Motion.price;positivity
  have t1:=scale_freq (ku.trans (le_mul_of_one_le_right ks du)) w t
  rw [show 2*(K*√(logSize n p))*(1+energy t) =
    2*K*(1+energy t)*√(logSize n p) by ring] at t1
  have u:=bill_bound (show 0≤2*K*(1+energy t) by positivity) en rn st.bn c ru bc
  have v:=(grow (show 0≤2*K by positivity) en rn c
    (le_add_of_nonneg_right et : 1≤1+energy t))
  have g:=u.trans (mul_le_mul_of_nonneg_right v (sq_nonneg _))
  refine (transform_price data sc st t kn an au ak t1 bd).trans
    ((mul_le_mul_of_nonneg_left g (by positivity)).trans_eq ?_)
  rw [peak,Real.exp_add,costK]
  ring

end OrdinaryWildThreeHalves.EvenFit.Signed
