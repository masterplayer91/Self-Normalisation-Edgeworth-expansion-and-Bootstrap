import HD44.KernelEstimate
import HD44.UBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (popLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C M K A t : ℝ}
variable {P Q : RowLaw p} {s d z a θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}
variable {Y : Correction.Faces n p} {F : Fin p → Cubic p}

/-- Full complex exponential for a selected population face. The real
and imaginary parts use the same signed numerator and centered threshold. -/
def popWave (Y : Correction.Faces n p) (a s d z : Vec p) (t : ℝ) (X : Rows n p) : ℂ :=
  let w := fun j => s j * popLinear n p j X - (Y j X - a j)
  Complex.exp (↑(∑ j,d j*w j) + ↑(t*(∑ j,z j*w j))*Complex.I)

theorem popWave_meas (hy : ∀ j, Measurable (Y j)) (a s d z : Vec p) (t : ℝ) :
    Measurable (popWave Y a s d z t) := by
  have m (j : Fin p) := Counts.SparseRank.pop_meas (n:=n) j
  unfold popWave
  fun_prop

theorem popWave_numerator (s d : Vec p) (X : Rows n p) :
    (∑ j,d j * (s j * popLinear n p j X)) = numerator n s d X := by
  rw [numerator,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,←mul_sum,popLinear]
  change d j * (s j * ((∑ i,clip n (X i) j)/√(n:ℝ))) =
    d j * (s j/√(n:ℝ) * ∑ i,clip n (X i) j)
  ring

theorem popWave_score (ht : ∀ j, θ j = s j * d j) (X : Rows n p) :
    numerator n s d X = ∑ i,score n θ (X i) := by
  rw [numerator]
  apply sum_congr rfl
  intro i _
  rw [score,Finset.sum_div]
  exact sum_congr rfl fun j _ => by rw [ht];ring

theorem popWave_part (hf : ∀ j, Y j = (F j).face) (s d : Vec p) (X : Rows n p) :
    (∑ j,d j * (s j * popLinear n p j X - (Y j X - (F j).const))) =
      numerator n s d X - cubicPart F (after n F (fun j => (F j).shift) X) d / √(Dsize n p) := by
  simp only [hf,Cubic.face,add_sub_cancel_left,mul_sub,sum_sub_distrib,popWave_numerator]
  simp only [cubicPart,Finset.sum_div,mul_div_assoc]
  rfl

/-- A deterministic phase compensates for the frozen imaginary part.
It has unit modulus and is independent of the sampled rows. -/
def popPhase (n : ℕ) (F : Fin p → Cubic p) (z : Vec p) (t : ℝ) :=
  Complex.exp (↑(-t * cubicPart F (fun j => (F j).shift) z / √(Dsize n p)) * Complex.I)

theorem popPhase_norm (n : ℕ) (F : Fin p → Cubic p) (z : Vec p) (t : ℝ) :
    ‖popPhase n F z t‖ = 1 := by
  simp [popPhase,Complex.norm_exp]

theorem popWave_decomposition (hf : ∀ j, Y j = (F j).face) (ht : ∀ j, θ j = s j * d j)
    (z : Vec p) (t : ℝ) (X : Rows n p) :
    popWave Y (fun j => (F j).const) s d z t X =
      popPhase n F z t * (exp (∑ i,score n θ (X i)) •
        blockWave n F (fun j => (F j).shift) s d z t X) := by
  unfold popWave
  dsimp only
  rw [popWave_part hf,popWave_part hf,popWave_score ht,popPhase,blockWave,
    Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

end HD44.Six.Osc.Retain
