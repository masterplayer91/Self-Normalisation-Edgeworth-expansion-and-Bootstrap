import HD44.SActive
import HD44.SCorrectionDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c C M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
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

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}

namespace Canon
open TrialPoly (Coord basisVec liftRow fixed pulse)
open Winner (dot freq)
variable {d : ℕ} {L : Fin d → Fin p → Params p}

/-- The loss from the implicit graph is independent of the derivative
directions. A single power of the location level is kept for summation. -/
theorem scale_bound (loc : Location n p q T) (dp : 1 ≤ d) (hd : d ≤ 6) :
    √(Dsize n p) * (q/√(Dsize n p))^d ≤ q * (√T)^5 := by
  have pos := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have tp := zero_le_one.trans loc.Ap
  have sq : q / √(Dsize n p) ≤ √T := by
    apply (div_le_iff₀ pos).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt tp,sq_sqrt (zero_le_one.trans size_lb)]
    exact loc.up
  have hq := loc.sp
  have eq : d = (d-1)+1 := by omega
  conv_lhs => rw [eq,pow_succ']
  rw [←mul_assoc,mul_div_cancel₀ _ pos.ne']
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) sq _).trans
      (pow_le_pow_right₀ (one_le_sqrt.mpr loc.Ap) (by omega))) hq.le

theorem through_ten (L : Fin d → Fin p → Params p) (l : Fin p) (sn : 0 ≤ s)
    (y : Full p) (hd : d ≤ 6) (f : Full p → ℝ) :
    (axes n q L l s sn).cost y (d+4) true f ≤ (axes n q L l s sn).cost y 10 true f := by
  suffices h : ∀ j : ℕ, d+4 ≤ j →
      (axes n q L l s sn).cost y (d+4) true f ≤ (axes n q L l s sn).cost y j true f from
    h _ (by omega)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (Jet.Frame.mono _ _ _ _ _)

theorem scale_cost (loc : Location n p q T) (dp : 1 ≤ d) (hd : d ≤ 6)
    {x y J R : ℝ} (jn : 0 ≤ J) (rn : 0 ≤ R)
    (bd : x ≤ (q/√(Dsize n p))^d * J * y) (yr : y ≤ R) :
    √(Dsize n p) * x ≤ q * ((√T)^5 * J) * R := by
  have qp := loc.sp
  refine (mul_le_mul_of_nonneg_left
    (bd.trans (mul_le_mul_of_nonneg_left yr (by positivity))) (sqrt_nonneg _)).trans ?_
  rw [←mul_assoc,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scale_bound loc dp hd) jn) rn

theorem charge_nonneg (bp : 1 ≤ B) (l : Fin p) (sn : 0 ≤ s) :
    0 ≤ obsCharge n D q a (Jet.Frame.tenPrice B) (pulse l s) I := by
  have hn := zero_le_one.trans (Jet.Frame.tenPrice_one bp)
  exact mul_nonneg (add_nonneg zero_le_one
    (sum_nonneg fun i _ => by unfold pulse; split <;> first | exact sn | exact le_rfl))
    (mul_nonneg (pow_nonneg hn _) (abs_nonneg _))

end Canon
