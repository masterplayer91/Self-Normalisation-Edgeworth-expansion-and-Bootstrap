import HD44.XCBounds
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Steps Tilt.Jet
open Osc.Cubic.Observed (Space)
open TrialPoly (horizontal firstBudget frame Arr Coord Spec basisVec covar marking marking_nn stretched)
open TrialPoly (pulse branching costPrice branching_lb branching_exponential pulse_sum_nn)
variable {H S B : ℝ} {D : Rows p p} {x₀ : Slot p → ℝ}

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def priceFirst (A B H T : ℝ) :=
  ∑ l ∈ Finset.range 4, Jet.Frame.loss A B l *
    (H * √T + 3^l*(3^l * Jet.Frame.invMajor A B l) * H * B)

theorem priceFirst_nn (an : 0 ≤ A) (bn : 0 ≤ B) (hn : 0 ≤ H) (T : ℝ) :
    0 ≤ priceFirst A B H T := by
  apply sum_nonneg
  intro k _
  have hp := Jet.Frame.inv_nn an bn k
  have hl := Jet.Frame.loss_nn an bn k
  positivity

variable {d : Jet.Frame (Option ι) (E × ℝ)} {y : E × ℝ} {R G : E × ℝ → ℝ}

theorem horiz_scale (loc : Location n p q T) (hn : 0 ≤ H)
    (u : Dsize n p * TrialPoly.horizontal d y k G ≤ H * q) :
    √(Dsize n p) * TrialPoly.horizontal d y k G ≤ H * √T := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tn := zero_le_one.trans loc.Ap
  have hq : q ≤ √T * √(Dsize n p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt tn,sq_sqrt dp.le]
    exact loc.up
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr dp)
  rw [←mul_assoc,Real.mul_self_sqrt dp.le,mul_comm (√(Dsize n p)),mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_left hq hn)

/-- The inverse vertical derivative cancels the q in the residual estimate,
uniformly over the three positive orders required by the cubic polynomial. -/
theorem budget_scaled (loc : Location n p q T) (hk : k ≤ 3)
    (an : 0 ≤ A) (cn : 0 ≤ C) (cb : C ≤ B)
    (r : √(Dsize n p) * TrialPoly.horizontal d y 3 R ≤ q*B)
    (g : q * d.cost y (k+1) true G ≤ H)
    (u : Dsize n p * TrialPoly.horizontal d y k G ≤ H * q) :
    √(Dsize n p) * firstBudget d y k A C R G ≤ priceFirst A B H T := by
  have hn := (mul_nonneg loc.sp.le (d.pos y _ _ _)).trans g
  have bn := cn.trans cb
  have h₁ := horiz_scale loc hn u
  have h₂ : √(Dsize n p) * TrialPoly.horizontal d y k R ≤ q*B :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => d.increase y hk _ _) (sqrt_nonneg _)).trans r
  have h₃ : d.cost y (k+1) true G * (√(Dsize n p) * TrialPoly.horizontal d y k R) ≤ H * B := by
    calc
      _ ≤ d.cost y (k+1) true G * (q*B) := mul_le_mul_of_nonneg_left h₂ (d.pos y _ _ _)
      _ = (q * d.cost y (k+1) true G) * B := by ring
      _ ≤ H * B := mul_le_mul_of_nonneg_right g bn
  have a := Jet.Frame.inv_nn an cn k
  have b := Jet.Frame.inv_nn an bn k
  have t := TrialPoly.maj_mono an cn cb k
  have l := TrialPoly.loss_mono an cn cb k
  have e := Jet.Frame.loss_nn an cn k
  have f := Jet.Frame.loss_nn an bn k
  unfold priceFirst
  refine le_trans ?_ (single_le_sum (f:=fun l => Jet.Frame.loss A B l *
    (H * √T + 3^l*(3^l * Jet.Frame.invMajor A B l) * H * B)) ?_ (mem_range.mpr (show k < 4 by omega)))
  · dsimp only [firstBudget]
    rw [mul_left_comm,mul_add,mul_left_comm (√(Dsize n p)) (_ * _) (TrialPoly.horizontal d y k R),
      mul_assoc (_ ^ k * _) (d.cost y (k+1) true G),mul_assoc (_ ^ k * _) H]
    have hn₁ := TrialPoly.horizontal_pos d y k G
    have hn₂ := TrialPoly.horizontal_pos d y k R
    have hn₃ := d.pos y (k+1) true G
    gcongr ?_ * (?_ + (3^k * (3^k * ?_)) * ?_)
  · intro i _
    have hp := Jet.Frame.inv_nn an bn i
    have hl := Jet.Frame.loss_nn an bn i
    positivity
end HD44.Six.Counts.SparseRank.Pop
