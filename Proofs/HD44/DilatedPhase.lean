import HD44.SwapRows
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

theorem choose_multiple (lo : 1 ≤ |t|) (n : ℕ) [NeZero n] :
    ∃ m : ℕ, √(n:ℝ) ≤ |(m:ℝ)*t| ∧
    (|(m:ℝ)*t| ≤ |t| ∨ |(m:ℝ)*t| ≤ 2*√(n:ℝ)) ∧
    (m:ℝ)^2 * min 1 (t^2/n) ≤ 4 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have tp := zero_lt_one.trans_le lo
  rcases le_total (√(n:ℝ)) |t| with h|h
  · refine ⟨1,by simpa,Or.inl (by simp),?_⟩
    simp only [Nat.cast_one,one_pow,one_mul]
    exact (min_le_left _ _).trans (by norm_num)
  let m := ⌈√(n:ℝ)/|t|⌉₊
  have low := (div_le_iff₀ tp).mp (Nat.le_ceil (√(n:ℝ)/|t|))
  have up : (m:ℝ)* |t| ≤ 2*√(n:ℝ) := by
    have r := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ √(n:ℝ)/|t|)) tp
    rw [add_mul,one_mul,div_mul_cancel₀ _ tp.ne'] at r
    unfold m;linarith
  refine ⟨m,by rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)],
    Or.inr (by rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]),?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ np]
  have v := pow_le_pow_left₀ (by positivity) up 2
  rw [mul_pow,mul_pow,sq_abs,sq_sqrt np.le] at v
  linarith

theorem extended_height (loc : Location n p q T)
    (u : |t| ≤ lastFrequency (goalRate n p/q) ∨ |t| ≤ 2*√(n:ℝ)) :
    |t| * widthScale n p ≤ bandPrice T * √(goalRate n p) := by
  rcases u with h|h
  · exact band_height loc h
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have f : √(n:ℝ) ≤ n := (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have e : (n:ℝ) * widthScale n p = goalRate n p := by
    have pos := zero_lt_one.trans_le np
    unfold widthScale goalRate;field_simp;ring
  have r : goalRate n p ≤ √(goalRate n p) := by
    have g := Real.sqrt_le_sqrt loc.small
    rw [sqrt_one] at g
    nlinarith [sqrt_nonneg (goalRate n p),Real.sq_sqrt (goal_pos (n:=n) (p:=p)).le]
  calc
    _ ≤ 2*(n:ℝ)*widthScale n p := mul_le_mul_of_nonneg_right
      (by linarith) (by unfold widthScale; positivity)
    _ = 2*goalRate n p := by rw [mul_assoc,e]
    _ ≤ _ := mul_le_mul (band_lb loc.Ap) r goal_pos.le
      (by linarith [band_lb loc.Ap])

theorem high_deficit (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ) (ac : mass n α ≤ H) (en : signal n α)
    (lo : √(n:ℝ) ≤ |t|)
    (hi : |t| ≤ lastFrequency (goalRate n p/q) ∨ |t| ≤ 2*√(n:ℝ))
    {g : Vec p → ℝ} (gm : Measurable g) (gb : ∀ x,|g x| ≤ T) :
    2*lossRate b ρ T ≤ 1-‖phi ((P:Measure (Vec p)).tilted g) (testPhase n α t)‖^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have et : 1 ≤ t^2/n := by
    have z := pow_le_pow_left₀ (sqrt_nonneg _) lo 2
    rw [sq_abs,Real.sq_sqrt np.le] at z
    exact (one_le_div np).mpr z
  have u := gap_trimmed law.mom mn law.gap bp ac en t
  rw [min_eq_left et,mul_one] at u
  have h := gap_pos bp ru
  have k : 0 < bandPrice T := lt_of_lt_of_le (by norm_num) (band_lb loc.Ap)
  have v := Real.sqrt_le_sqrt small.le
  rw [room,Real.sqrt_sq (by positivity),le_div_iff₀ (by positivity)] at v
  have e := mul_le_mul_of_nonneg_right (show M*H ≤ (M+1)*(H+1) by nlinarith)
    (mul_nonneg k.le (Real.sqrt_nonneg (goalRate n p)))
  have a := mul_le_mul_of_nonneg_left (extended_height loc hi) (show 0 ≤ 16*M*H by positivity)
  have r : gapConstant b ρ/2 ≤ 1-‖phi (P:Measure (Vec p)) (testPhase n α t)‖^2 := by
    unfold testPhase;linarith only [v,u,e,a]
  have m : Measurable (testPhase n α t) := measurable_const.mul ((poly_meas α).comp clip_meas)
  have w := r.trans (tilt_loss P gm gb m)
  change _ ≤ exp (2*T)^2 * (1-‖phi ((P:Measure (Vec p)).tilted g) (testPhase n α t)‖^2) at w
  rw [lossRate,←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith only [w]
end Osc
end HD44.Six
