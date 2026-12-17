import HD44.PopRetDilation
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

/-- At the upper frequency cut-off even the *full* monomial truncation
cost, including the linear monomials, tends to zero uniformly. -/
theorem upper_cost (_hn : 0 ≤ H)
    (hi : |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2) :
    |t| * widthScale n p ≤ H*√(goalRate n p) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dx := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le dx
  have ht : |t| * Dsize n p^3 ≤ H*(n:ℝ)^2 := by
    have e : (√(Dsize n p))^6 = Dsize n p^3 := by
      rw [show (√(Dsize n p))^6 = ((√(Dsize n p))^2)^3 by ring,Real.sq_sqrt dp.le]
    rw [←e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Real.one_le_sqrt.mpr dx)
      (show 6 ≤ 9 by decide)) (abs_nonneg t)).trans hi
  have eq : √(goalRate n p) = Dsize n p^3/n := by
    rw [goalRate,show Dsize n p^6 = (Dsize n p^3)^2 by ring,←div_pow,Real.sqrt_sq (by positivity)]
  rw [eq,widthScale]
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) np]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ Dsize n p^3*n by positivity)]

theorem either_cost (hn : 0 ≤ H) (rs : goalRate n p ≤ 1)
    (hi : |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2)
    (y : ℝ) (hh : |y| ≤ |t| ∨ |y| ≤ 2*√(n:ℝ)) :
    |y| * widthScale n p ≤ (H+2)*√(goalRate n p) := by
  have wp : 0 ≤ widthScale n p := by unfold widthScale;positivity
  rcases hh with h|h
  · exact ((mul_le_mul_of_nonneg_right h wp).trans (upper_cost hn hi)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have f : √(n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have e : (n:ℝ) * widthScale n p = goalRate n p := by
    have pos := zero_lt_one.trans_le np
    unfold widthScale goalRate;field_simp;ring
  have g := Real.sqrt_le_sqrt rs
  rw [sqrt_one] at g
  have l : goalRate n p ≤ √(goalRate n p) := by
    nlinarith [sqrt_nonneg (goalRate n p),Real.sq_sqrt (goal_pos (n:=n) (p:=p)).le]
  calc
    _ ≤ 2*(n:ℝ)*widthScale n p := mul_le_mul_of_nonneg_right (by linarith) wp
    _ = 2*goalRate n p := by rw [mul_assoc,e]
    _ ≤ _ := mul_le_mul (by linarith) l goal_pos.le (by linarith)

def budget (M A H b ρ : ℝ) :=
  min 1 ((gapConstant b ρ / (32*((M+1)*(A+1)*(H+2))))^2)

theorem budget_pos (mn : 0 ≤ M) (an : 0 ≤ A) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1) :
    0 < budget M A H b ρ := by
  have := gap_pos bp ru
  unfold budget
  positivity

theorem band_payment (mn : 0 ≤ M) (an : 0 ≤ A) (hn : 0 ≤ H)
    (bp : 0 < b) (ru : ρ < 1) (rs : goalRate n p < budget M A H b ρ)
    (hi : |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2)
    (y : ℝ) (hh : |y| ≤ |t| ∨ |y| ≤ 2*√(n:ℝ)) :
    16*M*A*|y| *widthScale n p ≤ gapConstant b ρ/2 := by
  unfold budget at rs
  obtain ⟨r1,r2⟩ := lt_min_iff.mp rs
  have s := Real.sqrt_le_sqrt r2.le
  have h := gap_pos bp ru
  rw [Real.sqrt_sq (by positivity),le_div_iff₀ (by positivity)] at s
  have u := mul_le_mul_of_nonneg_right (show M*A ≤ (M+1)*(A+1) by nlinarith)
    (show 0 ≤ (H+2)*√(goalRate n p) by positivity)
  have a := mul_le_mul_of_nonneg_left (either_cost hn r1.le hi y hh)
    (show 0 ≤ 16*M*A by positivity)
  linarith only [s,u,a]

end Osc.Retain
end HD44.Six
