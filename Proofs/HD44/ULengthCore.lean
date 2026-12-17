import HD44.PopRetShell
import HD44.PopRetFrozenTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On cutoff_log log_dim_room small_order)
open Counts.SparseRank (order)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p]
  {c C L M A B G t u : ℝ}

/-- The reserve for frozen rows is fixed before choosing the preliminary
block length. No frequency cutoff or sample size enters this quantity. -/
def lengthReserve (G A B L : ℝ) := 4*(exp 2 + L + 2+2*B)+4*B*(G+A+1)

theorem lengthReserve_nn (bn : 1 ≤ B) (ln : 0 ≤ L) (ap : 1 ≤ A) (gn : 0 ≤ G) :
    0 ≤ lengthReserve G A B L := by
  have an := zero_le_one.trans ap
  have bp := zero_le_one.trans bn
  unfold lengthReserve
  positivity

/-- A motion bound pays the total MGF cost with a reserve independent
of the preliminary length multiplier. -/
theorem length_mgf (bn : 1 ≤ B) (ln : 0 ≤ L) (ap : 1 ≤ A)
    (kp : 1 ≤ (k:ℝ)) (au : moveCost n p k m ≤ 1)
    (ue : u=(k:ℝ)*Dsize n p/(4*B)) :
    exp ((A+1)*Dsize n p + m*mgfBill n p u L B-u*lengthReserve G A B L) ≤
      exp (-G*((k:ℝ)*Dsize n p)) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have bp := zero_lt_one.trans_le bn
  have an := zero_le_one.trans ap
  have un : 0 ≤ u := by rw [ue];positivity
  have uB : u*(4*B) = (k:ℝ)*Dsize n p := (eq_div_iff (by positivity)).mp ue
  have sm : (m:ℝ) * mu n p^2 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_sqrt.mpr kp)) (Nat.cast_nonneg _)) au
  have cap := mul_le_mul_of_nonneg_right sm
    (show 0 ≤ 4*u*(exp 2 + L + 2+2*B) by positivity)
  have cost := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left dp.le kp)
    (show 0 ≤ A+1 by positivity)
  apply exp_le_exp.mpr
  unfold mgfBill lengthReserve
  linarith only [cap,cost,congrArg (fun x => x*(G+A+1)) uB]

theorem length_parameter (bn : 1 ≤ B) (kl : (k:ℝ) ≤ 2*logInv n p)
    (kx : (k:ℝ) ≤ Dsize n p) (ue : u=(k:ℝ)*Dsize n p/(4*B)) :
    0 ≤ u ∧ u ≤ Dsize n p^2 ∧ u*B ≤ logInv n p * Dsize n p := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have bp := zero_lt_one.trans_le bn
  have un : 0 ≤ u := by rw [ue];positivity
  have uB : u*(4*B) = (k:ℝ)*Dsize n p := (eq_div_iff (by positivity)).mp ue
  refine ⟨un,?_,?_⟩
  · have y := mul_le_mul_of_nonneg_right kx dp.le
    linarith only [y,uB,mul_le_mul_of_nonneg_left bn un,un]
  · linarith only [uB,mul_le_mul_of_nonneg_right kl dp.le,mul_nonneg un bp.le]

theorem length_motion (cp : 0 < c) (cn : 2 ≤ C) (kp : 1 ≤ (k:ℝ))
    (kx : (k:ℝ) ≤ Dsize n p) (du : 2 ≤ Dsize n p) (cut : C ≤ c^2*Dsize n p)
    (zc : (C/c^2)^2 ≤ Dsize n p) (size : C*(k:ℝ)^3*Dsize n p^2 ≤ n)
    (lo : c*√(k:ℝ)*(√(Dsize n p))^3 ≤ |t|) :
    0 < length n p k C t ∧ moveCost n p k (length n p k C t) ≤ 1 := by
  have cut' : C ≤ c^2*√(Dsize n p) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Real.le_sqrt_of_sq_le zc)
  obtain ⟨_,room⟩ := lower_size cp cn kp du cut size lo
  obtain ⟨_,_,ret⟩ := choose_length cn kp room
  obtain ⟨mp,_,rows⟩ := ret (length n p k C t) (by omega) le_rfl
  -- Only the first projection of motion is used, so its upper-band
  -- parameter can be chosen separately at each t.
  let H := |t| * (√(k:ℝ))^7*(√(Dsize n p))^9
  have hp : 0 ≤ H := by unfold H; positivity
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hi : H ≤ H*(n:ℝ)^2 := le_mul_of_one_le_right hp (one_le_pow₀ np)
  exact ⟨mp,(motion cp (by linarith : 0 ≤ C) hp kp kx cut' size lo hi rows).1⟩

end HD44.Six.Osc.Retain
