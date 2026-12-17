import HD44.WScale
import HD44.WPoint
import HD44.TrialFromLow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}


variable {T S sign r : ℝ}

def shiftSize (S M : ℝ) := (trialCost S M + 2) * (exp 1)^100

theorem shiftSize_nn (sn : 0 ≤ S) (M : ℝ) : 0 ≤ shiftSize S M := by
  unfold shiftSize trialCost slotC
  positivity

theorem shiftSize_cover (sn : 0 ≤ S) (M : ℝ) (kp : 0 < k) :
    trialCost S M + 2*(k:ℝ)^100 ≤ shiftSize S M ^ k := by
  have tn : 0 ≤ trialCost S M := by unfold trialCost slotC;positivity
  have a : (k:ℝ)^100 ≤ ((exp 1)^100)^k := by
    rw [pow_right_comm,←Real.exp_nat_mul,mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [add_one_le_exp (k:ℝ)]) _
  have u : 1 ≤ ((exp 1)^100)^k :=
    one_le_pow₀ (one_le_pow₀ (Real.one_le_exp zero_le_one))
  rw [shiftSize,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith only [tn] : 1 ≤ trialCost S M + 2) kp.ne') (by positivity))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right tn u) (mul_le_mul_of_nonneg_left a (by norm_num))

theorem shiftSize_goal (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) :
    goalRate n p ≤ colSum Y W I := by
  rw [colSum,price_id]
  exact (le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (W.nn i) (cc_nn Y i))).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => cc_nn Y i))

/-- One common spatial radius controls the signed column correction and
either smoothing shift, with both an absolute cap and a budget bound. -/
theorem shift_size (loc : Location n p q T) (ne : I.Nonempty)
    (W : Weights p C) (sn : 0 ≤ S) (hs : |sign| ≤ 1)
    (side : r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q))
    (rq : |r| * q ≤ 1) (M t : ℝ) :
    ∃ h : ℝ, 0 ≤ h ∧ q*h ≤ 2 ∧ q*h ≤ shiftSize S M ^ I.card * colSum Y W I ∧
      ∀ i ∈ I, |(TrialPoly.center Y W q t S M sign i+r)-boundAt (trim Y) q t i| ≤ h := by
  have qp := loc.sp
  have tn : 0 ≤ trialCost S M := by unfold trialCost slotC; positivity
  have cn := colSum_nn Y W I
  let c := (trialCost S M + 2*(I.card:ℝ)^100) * colSum Y W I
  have pn : 0 ≤ c := by unfold c;positivity
  refine ⟨min 2 c / q,div_nonneg (le_min (by norm_num) pn) qp.le,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ qp.ne']
    exact min_le_left _ _
  · rw [mul_div_cancel₀ _ qp.ne']
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_right (shiftSize_cover sn M ne.card_pos) cn)
  intro i hi
  let u := trialCost S M * (HD44.budget n 0 W Y + columnCost Y i)
  have un : 0 ≤ u := mul_nonneg tn (add_nonneg (HD44.budget_pos le_rfl _ _).le (cc_nn _ _))
  have w : u ≤ trialCost S M * colSum Y W I := by
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (single_le_sum (f:=columnCost Y) (fun j _ => cc_nn Y j) hi)) tn
  rw [TrialPoly.center,add_assoc,add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,columnShift,abs_of_nonneg
    (div_nonneg (le_min zero_le_one un) qp.le)]
  refine (add_le_add (mul_le_of_le_one_left
    (div_nonneg (le_min zero_le_one un) qp.le) hs) le_rfl).trans ?_
  rw [le_div_iff₀ qp,add_mul,div_mul_cancel₀ _ qp.ne']
  apply le_min
  · exact (add_le_add (min_le_left _ _) rq).trans (by norm_num)
  · unfold c
    rw [add_mul,shift_width_eq loc r side]
    exact add_le_add ((min_le_right _ _).trans w)
      (mul_le_mul_of_nonneg_left (shiftSize_goal Y W I) (by positivity))

end HD44.Six.Counts.SparseRank.Tiles
