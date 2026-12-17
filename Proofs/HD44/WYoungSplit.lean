import HD44.GaussShift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n k : ℕ} [NeZero n] {f q c B : ℝ} {h : Vec n} {E : Set (Vec n)}

def youngCost (f c B : ℝ) := B * (1 + 1/f^2) + c * (1/f^2 + 1/2)

theorem youngCost_nn (fp : 0 < f) (cn : 0 ≤ c) (bn : 0 ≤ B) :
    0 ≤ youngCost f c B := by
  unfold youngCost
  positivity

/-- The Gaussian log likelihood at shift (1+q²)h costs only
q²(1+q²/2) times the shift energy in excess of the original cost. -/
theorem young_energy (fp : 0 < f) (fq : f ≤ q) (cn : 0 ≤ c) (bn : 0 ≤ B)
    (low : dot h h ≤ c*k/q^2) :
    B*k*(1+q^2) + (1+q^2/2)*(dot h h*q^2) ≤ youngCost f c B * k * q^2 := by
  have qp := fp.trans_le fq
  have a : 1 ≤ 1/f^2*q^2 := by
    rw [one_div,←div_eq_inv_mul,one_le_div (sq_pos_of_pos fp)]
    exact pow_le_pow_left₀ fp.le fq 2
  have u : 1+q^2 ≤ (1+1/f^2)*q^2 := by linarith only [a]
  have v : 1+q^2/2 ≤ (1/f^2+1/2)*q^2 := by linarith only [a]
  have e := (le_div_iff₀ (sq_pos_of_pos qp)).mp low
  refine (add_le_add (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ B*k))
    ((mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1 + q^2/2)).trans
      (mul_le_mul_of_nonneg_right v (by positivity)))).trans_eq ?_
  unfold youngCost
  ring

theorem young_likelihood (fp : 0 < f) (fq : f ≤ q) (cn : 0 ≤ c) (bn : 0 ≤ B)
    (low : dot h h ≤ c*k/q^2) (z : Vec n) :
    likelihood h z ≤ exp (youngCost f c B)^k +
      exp (-B*k*(1+q^2)) * likelihood ((1+q^2) • h) z := by
  have u := young_energy fp fq cn bn low
  rcases le_total (dot h z) (youngCost f c B * k) with small|large
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (exp_pos _).le)
    rw [likelihood,←exp_nat_mul,exp_le_exp]
    linarith only [small,dot_nn h]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [likelihood,likelihood,dot_left,dot_scale,←exp_add,exp_le_exp]
    linarith only [u,mul_le_mul_of_nonneg_right large (sq_nonneg q)]

end HD44.Six.Counts.SparseRank.Tiles
