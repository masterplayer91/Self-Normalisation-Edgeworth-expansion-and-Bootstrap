import SelfNormalized.Section833Result
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {m : ℕ} {A a τ : ℝ}

/-- Constants do not depend on the number or size of the blocks or the dimension. -/
def markCost (L A K : ℝ) := 6*exp (2*A)*L + 2*(exp (2*A)*((L+1)/2))^2*K
def widthCost (M A K τ : ℝ) :=
  4*markCost (1+M) A K + 2*(17+9*|τ|)*(exp (2*A)*(6*M+M))
def energy (M τ : ℝ) := (factor τ)^2*(4*(6*M+M))

theorem price_bound [NeZero n] [NeZero m] {L : ℝ} (ln : 0 ≤ L)
    (bal : n ≤ 3*m) (dn : 1 ≤ D) (atilt : a^2 ≤ K*(D/n)) :
    secondPrice m L A a ≤ markCost L A K*(D/n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have mp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have bal' : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast bal
  have u : 1/(m:ℝ) ≤ 3*(D/n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ mp np,one_mul]
    exact bal'.trans (by nlinarith)
  have x := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*exp (2*A)*L by positivity)
  have y := mul_le_mul_of_nonneg_left atilt (show 0 ≤ 2*(exp (2*A)*((L+1)/2))^2 by positivity)
  unfold secondPrice markCost
  rw [mul_pow,mul_pow, sq_abs]
  simp only [div_eq_mul_inv] at x y ⊢
  linarith only [x,y]

theorem width_bound [NeZero n] [NeZero m] (mn : 0 ≤ M) (bal : n ≤ 3*m)
    (dn : 1 ≤ D) (atilt : a^2 ≤ K*(D/n)) (dsmall : d^2 ≤ D/n) :
    widthPrice m M A a τ d ≤ widthCost M A K τ*(D/n) := by
  have x := price_bound (A:=A) (show 0 ≤ 1+M by linarith) bal dn atilt
  have y := mul_le_mul_of_nonneg_left dsmall
    (show 0 ≤ 2*(17+9*|τ|)*(exp (2*A)*(6*M+M)) by positivity)
  unfold widthPrice widthCost
  linarith only [x,y]

#print axioms width_bound

end OrdinaryWildThreeHalves.Calibration
