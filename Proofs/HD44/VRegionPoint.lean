import HD44.VCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log small_order)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Fin p → Cubic p}
variable {N A L R : ℝ} {Y : Correction.Faces n p} {a s θ : Vec p} {I : Finset (Fin p)}
open Uniform.Cubic (On dir_l1_general inside pair)
open Counts.SparseRank (popLinear)

theorem region_meas_faces (hf : ∀ j,Y j = (F j).face) : ∀ j, Measurable (Y j) := by
  intro j
  rw [hf]
  exact (F j).face_m

theorem region_faces (norm : ∀ j,(F j).Normalized n P A)
    (hf : ∀ j,Y j = (F j).face) (ha : ∀ j,(F j).const = a j) (rn : 0 ≤ R) :
    ∀ X ∈ region n F R, ∀ j, |Y j X - a j| ≤ A*R^3 / √(Dsize n p) := by
  intro X hx j
  rw [hf j,Cubic.face,ha j,add_sub_cancel_left,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (r : Fin (F j).count) :
      |(F j).w r * (F j).value X r ^ 3| ≤ |(F j).w r| * R^3 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (show |(F j).value X r| ≤ R from hx j r) 3) (abs_nonneg _)
  refine (sum_le_sum fun r _ => b r).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (norm j).total (by positivity)

theorem region_linear (X : Rows n p) (j : Fin p) :
    |popLinear n p j X| ≤ (n:ℝ)*HD44.Six.cutoff n p/√(n:ℝ) := by
  rw [popLinear,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have c (i : Fin n) : |trim X i j| ≤ HD44.Six.cutoff n p := cap_core cut_pos.le (X i j)
  exact (sum_le_sum fun i _ => c i).trans_eq (by simp)

theorem region_point (norm : ∀ j,(F j).Normalized n P A)
    (hf : ∀ j,Y j = (F j).face) (ha : ∀ j,(F j).const = a j) (rn : 0 ≤ R)
    (s : Vec p) : ∃ B : ℝ, ∀ X ∈ region n F R, ∀ j, |point Y a s X j| ≤ B := by
  let b := (n:ℝ)*HD44.Six.cutoff n p/√(n:ℝ)
  have bp : 0 ≤ b := div_nonneg (mul_nonneg (Nat.cast_nonneg _) cut_pos.le) (sqrt_nonneg _)
  refine ⟨(∑ j,|s j|)*b + A*R^3/√(Dsize n p),?_⟩
  intro X hx j
  refine (abs_sub _ _).trans (add_le_add ?_ (region_faces norm hf ha rn X hx j))
  rw [abs_mul]
  exact mul_le_mul (single_le_sum (f:=fun i => |s i|) (fun _ _ => abs_nonneg _) (mem_univ j))
    (region_linear X j) (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

end HD44.Six.Osc.Retain
