import SelfNormalized.Section822Damp
import SelfNormalized.Section822Gaussian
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

structure Strip (n:ℕ) (J:Fin k↪Fin p) (h:Vec p→ℝ) (θ:Vec k) (s H T B c:ℝ) : Prop where
  hn : 0≤H
  tn : 0≤T
  bn : 0≤B
  bh : 1≤B*H^4
  bt : 1≤B*T^2
  upper : ∀ε:ℝ, ε^2=1 → ∀x∈guard J h H T, incline n ε J s (logSize n p) h θ x≤c

variable {J:Fin k ↪ Fin p} {s H T B c V:ℝ} {θ:Vec k}

def valAt (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k↪Fin p)
    (s:ℝ) (h:Vec p→ℝ) (H T ε:ℝ) :=
  factor P n (contour θ t) s (logSize n p) J h H T (signedZ n ε (contour θ t) J)

def rawFee (n:ℕ) (V B c R:ℝ) (i:ℕ) := fee c (2*V/√n) B i * R

theorem val_bounds [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (t:Vec k)
    (w:Scale (contour θ t) s (logSize n p) V) :
    let f:=valAt P n θ t J s h H T
    let R:=Motion.price k L M
    ‖even (f 1) (f (-1)) - (1+base P n (contour θ t) J)‖ ≤ rawFee n V B c R 4 ∧
    ‖odd (f 1) (f (-1))‖ ≤ rawFee n V B c R 3 := by
  let a:=contour θ t
  let z:=Z n a J
  let d:=shift n a s (logSize n p) J h
  have plus:signedZ n 1 a J=z:=by funext x;simp [signedZ,z]
  have minus:signedZ n (-1) a J= -z:=by funext x;simp [signedZ,z]
  have caps (ε:ℝ) (e:ε^2=1) : cap (guard J h H T) (signedZ n ε a J) d c := by
    intro x good
    rw [show (signedZ n ε a J x-d x).re = _ from phase_real n ε J s _ h θ t x]
    exact st.upper ε e x good
  have pl:=caps 1 (by norm_num)
  have mi:=caps (-1) (by norm_num)
  rw [plus] at pl
  rw [minus] at mi
  dsimp only [valAt]
  rw [plus,minus]
  exact row data sc w J st.hn st.tn st.bn st.bh st.bt pl mi

theorem val_real (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ:Vec k) (J:Fin k↪Fin p)
    (s:ℝ) (h:Vec p→ℝ) (H T ε:ℝ) :
    valAt P n θ 0 J s h H T ε =
      ↑(∫x,tilt n ε J s (logSize n p) h θ H T x ∂(P:Measure (Vec p)) : ℝ) := by
  unfold valAt factor mean
  rw [←integral_complex_ofReal]
  apply integral_congr_ae;filter_upwards with x
  unfold fw tilt
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good,Set.indicator_of_mem good,phase_eq,Complex.ofReal_exp]
    simp [incline,projection,linear,quadPart,imag]
  · rw [Set.indicator_of_not_mem good,Set.indicator_of_not_mem good];simp

end OrdinaryWildThreeHalves.EvenFit.Signed
