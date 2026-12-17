import HD44.RLiftObservedCore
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

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

def firstPrice (A B H T : ℝ) :=
  ∑ l ∈ Finset.range 3, Jet.Frame.loss A B l *
    (H * √T + 3^l*(3^l * Jet.Frame.invMajor A B l) * H * B)

theorem firstPrice_nn (an : 0 ≤ A) (bn : 0 ≤ B) (hn : 0 ≤ H) (T : ℝ) :
    0 ≤ firstPrice A B H T := by
  apply sum_nonneg
  intro k _
  have hp := Jet.Frame.inv_nn an bn k
  have hl := Jet.Frame.loss_nn an bn k
  positivity

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : Jet.Frame (Option ι) (E × ℝ)} {y : E × ℝ} {R G : E × ℝ → ℝ}

theorem horizontal_scaled (loc : Location n p q T) (hn : 0 ≤ H)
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
theorem firstBudget_scaled (loc : Location n p q T) (hk : k ≤ 2)
    (an : 0 ≤ A) (cn : 0 ≤ C) (cb : C ≤ B)
    (r : √(Dsize n p) * TrialPoly.horizontal d y 2 R ≤ q*B)
    (g : q * d.cost y (k+1) true G ≤ H)
    (u : Dsize n p * TrialPoly.horizontal d y k G ≤ H * q) :
    √(Dsize n p) * firstBudget d y k A C R G ≤ firstPrice A B H T := by
  have hn := (mul_nonneg loc.sp.le (d.pos y _ _ _)).trans g
  have bn := cn.trans cb
  have h₁ := horizontal_scaled loc hn u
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
  unfold firstPrice
  refine le_trans ?_ (single_le_sum (f:=fun l => Jet.Frame.loss A B l *
    (H * √T + 3^l*(3^l * Jet.Frame.invMajor A B l) * H * B)) ?_ (mem_range.mpr (show k < 3 by omega)))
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

end Observed
end Cubic
end Osc
end HD44.Six
