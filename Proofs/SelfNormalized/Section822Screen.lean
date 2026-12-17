import SelfNormalized.Section822Magnitude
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

structure Room (n p k:ℕ) (θ:Vec k) (s V B c L M ρ:ℝ) : Prop where
  real : Scale (contour θ 0) s (logSize n p) V
  mgf : tax n V B c (Motion.price k L M)≤1/n
  tv : variation c (2*V/√n) B * Motion.price k L M ≤ (1-ρ)/8

def screen (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k→Fin p) (a:ℝ) :=
  exp (peak P θ J / n - a*min 1 (energy t/n))

theorem screen_lower (data:dataClass P M κ U) (kn:0≤κ) (J:Fin k↪Fin p)
    (n:ℕ) (θ t:Vec k) (au:a≤1) :
    1 ≤ screen P n θ t J a * exp 1 := by
  have q:= (mul_nonneg kn (e_non θ)).trans (population_block_spectrum P data J θ).1
  have pp:0≤peak P θ J/n:=div_nonneg (by unfold peak;positivity) (Nat.cast_nonneg _)
  have h:0≤min 1 (energy t/n):=le_min zero_le_one (div_nonneg (e_non t) (Nat.cast_nonneg _))
  rw [screen,←exp_add]
  exact Real.one_le_exp (by linarith [mul_le_of_le_one_left h au,min_le_left (1:ℝ) (energy t/n)])

theorem screen_base (data:dataClass P M κ U) (J:Fin k↪Fin p)
    (n:ℕ) (θ t:Vec k) (an:0≤a) (ak:a≤κ/2) :
    ‖Complex.exp (base P n (contour θ t) J)‖ ≤ screen P n θ t J a := by
  rw [Complex.norm_exp,base_real,screen,exp_le_exp,peak]
  have q:κ*energy t ≤ bil (pop J P) t t :=(population_block_spectrum P data J t).1
  have f: a * energy t ≤ bil (pop J P) t t/2:= by
    linarith only [mul_le_mul_of_nonneg_right ak (e_non t),q]
  have g:=mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (energy t/n)) an
  rw [←mul_div_assoc] at g
  rw [sub_div,add_div]
  linarith only [g,div_le_div_of_nonneg_right f (Nat.cast_nonneg n),
    show (0:ℝ)≤1/n by positivity]

theorem screened [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (room:Room n p k θ s V B c L M ρ)
    (cr:projectedGap P m b ρ) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (t:Vec k) (ok:freqBand n L b (slack ρ) (coef n p t) t)
    (ac:a≤Motion.contraction b (slack ρ)) (he:ε^2=1) :
    ‖valAt P n θ t J s h H T ε‖ ≤ screen P n θ t J a := by
  have q:=damp data sc he room.real st.hn st.tn st.bn st.bh st.bt
    (st.upper ε he) cr kp km bp rn ru room.tv t ok
  have mn:=le_min zero_le_one (div_nonneg (e_non t) (Nat.cast_nonneg n))
  have v:1-Motion.contraction b (slack ρ)*min 1 (energy t/n) ≤
      exp (-(a*min 1 (energy t/n))) := by
    refine le_trans ?_ (add_one_le_exp _);linarith [mul_le_mul_of_nonneg_right ac mn]
  refine q.trans ?_
  rw [screen,Real.exp_sub,div_eq_mul_inv _ (exp _),←Real.exp_neg]
  have mnn:0≤∫x,tilt n ε J s (logSize n p) h θ H T x ∂(P:Measure (Vec p)):=integral_nonneg (fun x=>tilt_nn ..)
  exact (mul_le_mul_of_nonneg_left v mnn).trans
    (mul_le_mul_of_nonneg_right (real_magnitude data sc st he room.real room.mgf) (exp_nonneg _))

end OrdinaryWildThreeHalves.EvenFit.Signed
