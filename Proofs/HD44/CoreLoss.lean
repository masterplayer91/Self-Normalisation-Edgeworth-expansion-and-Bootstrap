import HD44.Selection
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

/-- Scalar truncation for the retained core. Here r is k². -/
theorem truncate_sq (xp : 0 ≤ x) (qp : 0 ≤ q) (qx : q ≤ x)
    (rp : 0 < r) (qr : q*r ≤ 1) (bu : 1 ≤ B) (v : ℝ) :
    q*v^2 ≤ B*min 1 (x*v^2) + q*v^4/(B*r) := by
  have bp : 0 < B := by linarith
  have vn := sq_nonneg v
  rcases le_total (v^2) (B*r) with sm|lg
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_min_of_nonneg _ _ bp.le]
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left sm qp, mul_le_mul_of_nonneg_left qr bp.le]
    · exact (mul_le_mul_of_nonneg_right qx vn).trans (le_mul_of_one_le_left (by positivity) bu)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < B*r)]
    calc
      _ ≤ q*v^2*v^2 := mul_le_mul_of_nonneg_left lg (by positivity)
      _ = _ := by ring

/-- Every direction pays n times the capped squared frequency, up to constants. -/
theorem projected (xp : 0 ≤ x) (rp : 0 < r) (bu : 1 ≤ B)
    (qp : 0 ≤ q) (qx : q ≤ x) (qr : q*r ≤ 1)
    (v u : Fin n → ℝ) (core : ∀ i, v i ^ 2 ≤ u i ^ 2)
    (sec : a*N ≤ ∑ i, v i ^ 2) (four : ∑ i, v i ^ 4 ≤ a*N*(B*r)/2) :
    a*N*q/(2*B) ≤ ∑ i, min 1 (x*u i ^ 2) := by
  have bp : 0 < B := by linarith
  have h1 := sum_le_sum (s:=univ) fun i _ => (truncate_sq xp qp qx rp qr bu (v i)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left (core i) xp)) bp.le) _)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← mul_sum] at h1
  have h2 : (q * ∑ i, v i ^ 4)/(B*r) ≤ q*(a*N)/2 := by
    rw [div_le_iff₀ (by positivity : 0 < B*r)]
    nlinarith [mul_le_mul_of_nonneg_left four qp]
  rw [div_le_iff₀ (by positivity : 0 < 2*B)]
  nlinarith [mul_le_mul_of_nonneg_left sec qp]

/-- Bernoulli sampling costs for all multi-row terms, repeated indices allowed. -/
theorem budget {ι : Type*} [Fintype ι] {T : ι → Sel.block n} {w : ι → ℝ}
    (sp : 0 ≤ s) (su : s ≤ 1) (wn : ∀ j, 0 ≤ w j)
    (two : ∀ j, 2 ≤ (T j).card) (mass : ∑ j,w j ≤ M) :
    ∑ j,w j*s^(T j).card ≤ M*s^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (sq_nonneg s))
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one sp su (two j)) (wn j)

theorem columns {A : Fin p → Fin n → ℝ} (sp : 0 ≤ s)
    (small : s*D^2 ≤ D) (lp : log (4*p) ≤ 2*D)
    (cap : ∀ j, ∑ i,A j i ≤ D^2) (j : Fin p) :
    s*(2*∑ i,A j i) + log (4*p) ≤ 4*D := by
  nlinarith [mul_le_mul_of_nonneg_left (cap j) sp]
end Uniform
end HD44.Six
