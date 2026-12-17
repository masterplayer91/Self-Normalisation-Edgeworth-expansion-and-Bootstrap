import HD44.RBlockSolveRec
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open Steps Tilt.Jet Tilt.Jet.Score
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p : ℕ} {I : Finset (Fin p)} {A B R : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {v : V → Vec p} {w : Vec p}
variable {G : Fin p → Fin p → ℝ} {H : V → Fin p → Fin p → ℝ}

/-- One dimension-independent exponential base for four derivatives. -/
def solvePrice (B : ℝ) := (4 * (1 + 16*B^2))^4

theorem solvePrice_one (bp : 1 ≤ B) : 1 ≤ solvePrice B := by
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_right (by positivity)))

namespace Solve

lemma absorb (B : ℝ) (n : ℕ) : growth B n ^ 4 ≤ solvePrice B ^ n := by
  unfold solvePrice
  rw [←pow_mul,mul_comm 4 n,pow_mul]
  refine pow_le_pow_left₀ (zero_le_one.trans (growth_one B n)) ?_ _
  by_cases z : n = 0
  · simp [growth,z]
  have nn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have sn : (n:ℝ)^2 ≤ 4^n := by
    refine (pow_le_pow_left₀ (by positivity) nn 2).trans_eq ?_
    rw [←pow_mul,mul_comm n 2,pow_mul]
    norm_num
  have p : 1 ≤ 1+16*B^2 := le_add_of_nonneg_right (by positivity)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ p z) (by positivity))
  unfold growth
  linarith only [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4),
    mul_le_mul_of_nonneg_right sn (sq_nonneg B)]

lemma last (n : ℕ) (bp : 1 ≤ B) (R : ℝ) :
    |(1:ℝ)/2| * (n * (n * (R * (16 * (B*(growth B n ^ 3 * R))))))
       ≤ solvePrice B ^ n * R^2 := by
  have gn := zero_le_one.trans (growth_one B n)
  have bn := zero_le_one.trans bp
  have cmp : |(1:ℝ)/2| * (n * (n * (R * (16 * (B*(growth B n ^ 3 * R)))))) =
      (8*n^2*B) * (growth B n ^ 3 * R^2) := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  rw [cmp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb B n) (sq_nonneg R))
  have c : 8*(n:ℝ)^2*B ≤ growth B n := by
    unfold growth
    linarith only [mul_le_mul_of_nonneg_left (show B ≤ B^2 by nlinarith) (sq_nonneg (n:ℝ)),
      mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg B)]
  refine (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ growth B n ^ 3 * R^2)).trans_eq ?_
  ring

end Solve

end HD44.Six.Counts.SparseRank.TrialPoly
