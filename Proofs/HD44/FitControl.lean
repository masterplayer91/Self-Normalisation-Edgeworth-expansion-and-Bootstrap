import HD44.Contractions
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}

def bump (ω : Weights p C) (reserve : (∑ j,ω.w j) + 1 ≤ C) (j : Fin p) :
    Weights p C where
  w k := ω.w k + if k = j then 1 else 0
  nn k := add_nonneg (ω.nn k) (by split <;> norm_num)
  mass := by simpa [sum_add_distrib] using reserve

theorem bump_budget (E : Envelope p B) (ω : Weights p C)
    (reserve : (∑ j,ω.w j) + 1 ≤ C) (j : Fin p) (x : Rows n p) :
    budget n 0 (E.weights (bump ω reserve j)) x =
      budget n 0 (E.weights ω) x + columnCost x j := by
  rw [split_price,split_price,price_id,price_id]
  simp [bump,add_mul,sum_add_distrib,ite_mul]
  <;> ring

theorem control_bound (E : Envelope p B) (ω : Weights p C)
    (bound : 5*√(8*B) ≤ J) (e : Energy x) :
    5*total E x ≤ J*√(budget n 0 (E.weights ω) x) := by
  apply (mul_le_mul_of_nonneg_left (total_bound E ω e) (by norm_num : (0:ℝ) ≤ 5)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (sqrt_nonneg _)

theorem h_size (E : Envelope p B) (F : Table E n) (ω : Weights p C)
    (bound : 5*√(8*B) ≤ J) (e : Energy x) (f : Controlled E F x η a) :
    |h E F x a| ≤ J*√(budget n 0 (E.weights ω) x) :=
  (point E F f (by norm_num : |(1:ℝ)| ≤ 5)).trans (control_bound E ω bound e)

def ArrayFit (ν : ProbabilityMeasure ℝ) (E : Envelope p B) (F : Table E n)
    (x : Rows n p) (ω : Weights p C) (η a J A : ℝ) :=
  trimmedFit ν x a (η/2) (scale J A * budget n 0 (E.weights ω) x)
    (contraction E F (Wild45.raw ν 4) x)

theorem control_run (E : Envelope p B) (F : Table E n) (ω : Weights p C)
    (bound : 5*√(8*B) ≤ J) (e : Energy x) (f : Controlled E F x η a)
    {ν : ProbabilityMeasure ℝ} (u : ν = Wild45.W₁ ∨ ν = Wild45.W₂)
    (fit : ArrayFit ν E F x ω η a J A) :
    expansion ν x (E.weights ω) η a J A (corrected ν (h E F x) (g E F x)) := by
  have m : |Wild45.raw ν 4| ≤ 5 := by
    obtain ⟨m₁,m₂,_,_⟩ := Wild45.actual_moments
    rcases u with rfl|rfl
    · rw [m₁]; norm_num
    · rw [m₂,abs_of_pos (by norm_num : (0:ℝ) < 21/5)]; norm_num
  have b := control_bound E ω bound e
  rw [affine]
  refine ⟨fit,(point E F f m).trans b,?_⟩
  intro t ht
  exact (change_level E F f m ht).trans (mul_le_mul_of_nonneg_right b (abs_nonneg _))

end Correction
end HD44.Six
