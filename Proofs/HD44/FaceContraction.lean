import HD44.UniformFrequency
import HD44.KernelEstimate
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

def contract (a : Fin p → ι → ℝ) (d : Vec p) (y x : ℝ) : ι → ℝ :=
  fun i => -(y/x)*(∑ j,d j * a j i)

theorem poly_contract (a : Fin p → ι → ℝ) (d : Vec p) (y x : ℝ) (b : Base ι) :
    poly (contract a d y x) b = -(y/x)*(∑ j,d j * poly (a j) b) := by
  simp only [poly,contract,mul_assoc,←mul_sum]
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem contract_le (ca : ∀ j, ∑ i, |a j i| ≤ C) (yn : 0 ≤ y) (xp : 0 < x)
    (d : Vec p) :
    (∑ i,|contract a d y x i|)*x ≤ C*y*(∑ j,|d j|) := by
  simp only [contract,abs_mul,abs_neg,abs_div,abs_of_nonneg yn,abs_of_pos xp,←mul_sum]
  rw [mul_right_comm,div_mul_cancel₀ _ xp.ne']
  have q : ∑ i, |∑ j,d j*a j i| ≤ (∑ j,|d j|)*C := by
    refine (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_comm,sum_mul]
    apply sum_le_sum
    intro j _
    simp only [abs_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_left (ca j) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left q yn).trans_eq (by ring)

def signDir (s d : Vec p) : Vec p := fun j => d j * s j

theorem sign_on (s : Vec p) (hd : On d I) : On (signDir s d) I := by
  intro j hj
  simp [signDir,hd j hj]

theorem sign_norm (ss : ∀ j, |s j| = 1) (d : Vec p) :
    ∑ j, signDir s d j^2 = ∑ j, d j^2 := by
  apply sum_congr rfl
  intro j _
  rw [signDir,mul_pow,←sq_abs (s j),ss,one_pow,mul_one]

theorem linear_score (Y : Rows n p) (s d : Vec p) (y : ℝ) (w : Vec n) :
    ∑ i,frequency Y (signDir s d) y i*w i =
      y*(∑ j,d j*(s j*fitLinear Y j w)) := by
  simp only [frequency,project,signDir,fitLinear,weighted,
    sum_mul,mul_sum,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

end Cubic
end Uniform
end HD44.Six
