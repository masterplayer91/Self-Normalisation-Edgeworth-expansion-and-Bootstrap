import HD44.UChangeCauchy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C G W : ℝ}
variable {P Q : RowLaw p} {θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {g : Ω → ℝ} {U : Set Ω}

/-- The second moment costs C and division by the lower bound for the
normalizing constant costs C once more after Cauchy. -/
theorem transfer_tilt (bg : BD g)
    (top : Z μ (fun x => 2*g x) ≤ exp (C*W))
    (low : exp (-(C*W)) ≤ Z μ g)
    (rare : μ.real U ≤ exp (-((3*C+2*G)*W))) :
    (μ.tilted g).real U ≤ exp (-(G*W)) := by
  let b := (2*C+G)*W
  have e := (tilt_cauchy bg U b).trans (add_le_add
    (mul_le_mul_of_nonneg_left top (exp_nonneg _))
    (mul_le_mul_of_nonneg_right rare (exp_nonneg _)))
  have h₁ : -b + C*W = -(C*W) + -(G*W) := by unfold b; ring
  have h₂ : -((3*C+2*G)*W) + b = -(C*W) + -(G*W) := by unfold b; ring
  rw [←exp_add,←exp_add,h₁,h₂,exp_add,←two_mul] at e
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right low measureReal_nonneg).trans
      (le_of_mul_le_mul_left e (by norm_num : (0:ℝ) < 2))) (exp_pos _)

theorem transfer_score
    (eq : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ))
    (top : (∫ x, exp (2*score n θ x) ∂(P : Measure (Vec p))) ^ n ≤
      exp (C * I.card * Dsize n p))
    (low : exp (-(C * I.card * Dsize n p)) ≤ (Z (P:Measure (Vec p)) (score n θ)) ^ n)
    (rare : (sample P n).real D ≤ exp (-((3*C+2*G) * I.card * Dsize n p))) :
    (sample Q n).real D ≤ exp (-(G * I.card * Dsize n p)) := by
  rw [sample_tilt eq,mul_assoc]
  rw [←doubleScore_Z,mul_assoc] at top
  rw [←sumScore_Z,mul_assoc] at low
  rw [mul_assoc] at rare
  exact transfer_tilt (sumScore_bdd n θ) top low rare

end HD44.Six.Osc.Retain
