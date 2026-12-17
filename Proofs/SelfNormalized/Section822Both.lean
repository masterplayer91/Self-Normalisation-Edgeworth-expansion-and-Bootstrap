import SelfNormalized.Section822Sieve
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
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}

theorem marks_motion (P:ProbabilityMeasure (Vec p)) (F:Table p) (a:ℝ) (x:Rows n p) :
    motion (Moving.marks n F P a) x=Moving.swing P F a x := by
  rw [motion,offset,←mul_div_assoc]
  exact Moving.shift_full x

theorem both (P:ProbabilityMeasure (Vec p)) (F:Table p) (a H T:ℝ) (sn:0≤s)
    (x:Rows n p) (j:Fin p) :
    s < |mark (Moving.marks n F P a) H T s x j| ↔
    x∈ready n (Moving.marks n F P a) H T s j ∧ s<Moving.linearTest P F a s x j := by
  have t:=mark_equiv x (Moving.marks n F P a) H T sn j true
  have f:=mark_equiv x (Moving.marks n F P a) H T sn j false
  simp only [pm, if_true, Bool.false_eq_true, if_false, one_mul,neg_one_mul] at t f
  rw [lt_abs,t,f,←and_or_left]
  unfold line Moving.linearTest
  simp only [one_mul,neg_one_mul,neg_div,marks_motion,Moving.swing]
  have l:=le_abs_self ((∑i,x i j)/√n)
  have z:=neg_le_abs ((∑i,x i j)/√n)
  refine and_congr_right fun _=> ?_
  constructor
  · rintro (q|q) <;> linarith
  intro q
  rcases le_total 0 ((∑i,x i j)/√n) with e|e
  · left; rw [abs_of_nonneg e] at q;linarith
  · right;rw [abs_of_nonpos e] at q;linarith

end OrdinaryWildThreeHalves.EvenFit.Signed
