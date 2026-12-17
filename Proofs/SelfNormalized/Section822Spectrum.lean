import SelfNormalized.Section822Screen
import SelfNormalized.Section822Power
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

def err (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k↪Fin p)
    (s:ℝ) (h:Vec p→ℝ) (H T:ℝ) :=
  let f:=valAt P n θ t J s h H T
  even ((f 1)^n) ((f (-1))^n) - Complex.exp (quad (contour θ t) 0 (pop J P))

theorem screen_pow [NeZero n] (P:ProbabilityMeasure (Vec p)) (θ t:Vec k) (J:Fin k→Fin p) (a:ℝ) :
    screen P n θ t J a^n = exp (peak P θ J)*exp (-(a*min (n:ℝ) (energy t))) := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:min 1 (energy t/n)=min (n:ℝ) (energy t)/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  rw [screen,←exp_nat_mul,e,←exp_add]
  congr 1;field_simp;ring

theorem base_pow [NeZero n] (P:ProbabilityMeasure (Vec p)) (a:Fin k→ℂ) (J:Fin k→Fin p) :
    Complex.exp (base P n a J)^n = Complex.exp (quad a 0 (pop J P)) := by
  have nn:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [base_as,←Complex.exp_nat_mul,mul_div_cancel₀ _ nn]

theorem transform_price [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (t:Vec k) (kn:0≤κ)
    (an:0≤a) (au:a≤1) (ak:a≤κ/2)
    (w:Scale (contour θ t) s (logSize n p) W)
    (bd:∀ε:ℝ,ε^2=1 → ‖valAt P n θ t J s h H T ε‖ ≤ screen P n θ t J a) :
    ‖err P n θ t J s h H T‖ ≤ exp (peak P θ J)*exp (-(a*min (n:ℝ) (energy t))) *
      bill n W B c (Motion.price k L M) := by
  obtain ⟨e,o⟩:=val_bounds data sc st t w
  have q:=paired_power n (screen_lower data kn J n θ t au)
    (bd 1 (by norm_num)) (bd (-1) (by norm_num))
    (screen_base data J n θ t an ak) (base_bound data J n w.wave) e o
  rw [screen_pow,base_pow] at q
  exact q

end OrdinaryWildThreeHalves.EvenFit.Signed
