import HD44.BandScale
import HD44.TiltTensor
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

def lossRate (b ρ T : ℝ) := gapConstant b ρ / (4*exp (2*T)^2)
def room (M H T b ρ : ℝ) :=
  (gapConstant b ρ / (32*((M+1)*(H+1)*bandPrice T)))^2

theorem loss_pos (T : ℝ) (bp : 0 < b) (ru : ρ < 1) : 0 < lossRate b ρ T := by
  have := gap_pos bp ru;unfold lossRate;positivity

theorem room_pos (mn : 0 ≤ M) (hn : 0 ≤ H) (tp : 1 ≤ T) (bp : 0 < b) (ru : ρ < 1) :
    0 < room M H T b ρ := by
  have := gap_pos bp ru
  have k : 0 < bandPrice T := lt_of_lt_of_le (by norm_num) (band_lb tp)
  unfold room; positivity

theorem scale_bill (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (loc : Location n p q T) (small : goalRate n p < room M H T b ρ)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q)) :
    16*M*H*|t| *widthScale n p ≤ gapConstant b ρ/2*min 1 (t^2/n) := by
  have h := gap_pos bp ru
  have k : 0 < bandPrice T := lt_of_lt_of_le (by norm_num) (band_lb loc.Ap)
  have v := Real.sqrt_le_sqrt small.le
  rw [room,Real.sqrt_sq (by positivity),le_div_iff₀ (by positivity)] at v
  have u := mul_le_mul_of_nonneg_right (show M*H ≤ (M+1)*(H+1) by nlinarith)
    (mul_nonneg k.le (Real.sqrt_nonneg (goalRate n p)))
  have l : 16*M*H*(bandPrice T * √(goalRate n p)) ≤ gapConstant b ρ/2 := by
    linarith only [u,v]
  rw [mul_assoc (16*M*H)]
  refine (mul_le_mul_of_nonneg_left (damping_scale loc lo hi) (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right l (by positivity)

def signal (n : ℕ) (a : Index p → ℝ) :=
  1/(n:ℝ) ≤ ∑ e ∈ liftIndices p 4,a e^2
def testPhase (n : ℕ) (a : Index p → ℝ) (t : ℝ) (x : Vec p) :=
  t*poly a (clip n x)

theorem trimmed_deficit (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ) {α : Index p → ℝ}
    (ac : mass n α ≤ H) (en : signal n α)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q)) :
    gapConstant b ρ/2*min 1 (t^2/n) ≤
      1 - ‖phi (P:Measure (Vec p)) (testPhase n α t)‖^2 := by
  unfold testPhase
  linarith only [scale_bill mn hn bp ru loc small lo hi,
    gap_trimmed law.mom mn law.gap bp ac en t]

theorem tilted_gap (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ) {α : Index p → ℝ}
    (ac : mass n α ≤ H) (en : signal n α)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q))
    {g : Vec p → ℝ} (gm : Measurable g) (gb : ∀ x,|g x| ≤ T) :
    ‖phi ((P:Measure (Vec p)).tilted g) (testPhase n α t)‖ ≤
      exp (-(lossRate b ρ T * min 1 (t^2/n))) := by
  have v := trimmed_deficit mn hn bp ru law loc small ac en lo hi
  have f : Measurable (testPhase n α t) := measurable_const.mul ((poly_meas α).comp clip_meas)
  have a := v.trans (tilt_loss P gm gb f)
  let y := ‖phi ((P:Measure (Vec p)).tilted g) (testPhase n α t)‖
  change _ ≤ exp (2*T)^2 * (1-y^2) at a
  have h : lossRate b ρ T * min 1 (t^2/n) ≤ 1-y := by
    rw [lossRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [a,mul_nonneg (sq_nonneg (exp (2*T))) (sq_nonneg (1-y))]
  exact le_trans (by linarith only [h] : y ≤ -(lossRate b ρ T * min 1 (t^2/n))+1)
    (add_one_le_exp _)
end Osc
end HD44.Six
