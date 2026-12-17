import SelfNormalized.Section822Strip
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

def tax (n:ℕ) (V B c R:ℝ) := rawFee n V B c R 4 + rawFee n V B c R 3
def peak (P:ProbabilityMeasure (Vec p)) (θ:Vec k) (J:Fin k→Fin p) :=
  bil (pop J P) θ θ /2 + 1

theorem real_magnitude [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (he:ε^2=1)
    (w:Scale (contour θ 0) s (logSize n p) V)
    (small:tax n V B c (Motion.price k L M)≤1/n) :
    (∫x,tilt n ε J s (logSize n p) h θ H T x ∂(P:Measure (Vec p))) ≤ exp (peak P θ J/n) := by
  let f:=valAt P n θ 0 J s h H T
  let A:=1+base P n (contour θ 0) J
  obtain ⟨e,o⟩:=val_bounds data sc st 0 w
  have t:‖f ε-A‖ ≤ 1/(n:ℝ) := by
    rcases sq_eq_one_iff.mp he with a|a
    · rw [a,show f 1 - A=even (f 1) (f (-1))-A+odd (f 1) (f (-1)) by
         unfold even odd;ring]
      exact (norm_add_le ..).trans ((add_le_add e o).trans small)
    · rw [a,show f (-1) - A=even (f 1) (f (-1))-A-odd (f 1) (f (-1)) by
         unfold even odd;ring]
      exact (norm_sub_le ..).trans ((add_le_add e o).trans small)
  have q:= (Complex.re_le_norm _).trans t
  unfold f A at q
  rw [val_real,base_zero,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.one_re] at q
  apply le_trans _ (add_one_le_exp _)
  unfold peak;rw [add_div];linarith

theorem magnitude [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (he:ε^2=1)
    (w:Scale (contour θ 0) s (logSize n p) V)
    (small:tax n V B c (Motion.price k L M)≤1/n) (t:Vec k) :
    ‖valAt P n θ t J s h H T ε‖ ≤ exp (peak P θ J/n) := by
  let D:=logSize n p
  have i:=tilt_int (P:=P) sc.meas (st.upper ε he)
  unfold valAt factor mean
  refine (norm_integral_le_of_norm_le i ?_).trans (real_magnitude data sc st he w small)
  filter_upwards with x
  unfold fw tilt
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good,Set.indicator_of_mem good,Complex.norm_exp,phase_real]
  · rw [Set.indicator_of_not_mem good,Set.indicator_of_not_mem good,norm_zero]

end OrdinaryWildThreeHalves.EvenFit.Signed
