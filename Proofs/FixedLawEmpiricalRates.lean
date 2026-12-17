import GeneralVarianceRate
import RadialCramerGap
import DoubleEmpiricalEndpoint
import OrdinaryAbsoluteEndpoint
open MeasureTheory Real Set Filter
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

/-- Fixed-law Theorem 3.2 in the original units. The Cramér condition is expressed
as a radial limsup and the error constant is chosen after fixing the population. -/
theorem upper_calibrated_fixed_law {p : ℕ} [NeZero p] (P : RowLaw p) {η M κ K : ℝ}
    (ep : 0 < η) (eu : η ≤ 1/2) (mp : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K)
    (zero : ∀ i, ∫ x : Vec p, x i ∂(P : Measure (Vec p)) = 0) (pos : ∀ i, 0 < correl P i i)
    (mom : scaledMoment P 4 M) (spec : correlationInterval P κ K)
    (cramer : limsup (liftTailModulus (standardizedLaw P) 3) atTop < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      uniformError P (fun x a => empiricalDouble (n:=n) .upper x η a) η ≤ C/(n:ℝ) := by
  obtain ⟨b,ρ,bp,_,r1,gap⟩ := (radial_cramer_iff _ _).mp cramer
  obtain ⟨C,cp,run⟩ := fixed_rate_general_variance p .calibratedUpper ep eu
    (EmpiricalPrice.manuscript_theorem_3_2 p ep eu mp kp Kp bp r1)
  exact ⟨C,cp,fun n _ => by simpa [rule] using run n P zero pos mom spec gap⟩

/-- Fixed-law Theorem 3.3 in the original units. Reflection of the acceptance cube
permits the weaker degree-two Cramér condition. -/
theorem absolute_ordinary_fixed_law {p : ℕ} [NeZero p] (P : RowLaw p) {η M κ K : ℝ}
    (ep : 0 < η) (eu : η ≤ 1/2) (mp : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K)
    (zero : ∀ i, ∫ x : Vec p, x i ∂(P : Measure (Vec p)) = 0) (pos : ∀ i, 0 < correl P i i)
    (mom : scaledMoment P 4 M) (spec : correlationInterval P κ K)
    (cramer : limsup (liftTailModulus (standardizedLaw P) 2) atTop < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      uniformError P (empiricalSingle (n:=n) .absolute) η ≤ C/(n:ℝ) := by
  obtain ⟨b,ρ,bp,_,r1,gap⟩ := (radial_cramer_iff _ _).mp cramer
  obtain ⟨C,cp,run⟩ := fixed_rate_general_variance p .directAbsolute ep eu
    (EmpiricalCube.manuscript_theorem_3_3 p ep eu mp kp Kp bp r1)
  exact ⟨C,cp,fun n _ => by simpa [rule] using run n P zero pos mom spec gap⟩

end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.upper_calibrated_fixed_law
#print axioms SelfNormalized.EmpiricalEndpoint.absolute_ordinary_fixed_law
