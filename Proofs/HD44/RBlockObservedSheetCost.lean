import HD44.RBlockObservedSheetSum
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

variable {A' B' : ℝ}


/-- Positive-order derivatives of the correction are paid for by the two
sheets on each minor; the value is kept outside the sum. -/
theorem positive_of_sheets [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a) (d : Jet.Frame (Slot p) (Slot p → ℝ)) (k : ℕ) :
    positiveCost d x₀ k (correctionAt P n q a) ≤ sheetTotal P n q a d x₀ k := by
  have sm := block_regular h.gate.safeX h.reg
  have ev := event_regular h.gate.safeX h.reg
  have u (I : Finset (Fin p)) (hi : I.card ≤ order n p) (vs : List (Params p)) :
      ContDiffAt ℝ ∞ (fun x => Steps.jet vs (responseAt n (scatter P n x) q a I) 0) x₀ :=
    smooth_partial (joint_response eq h sm ev hi) vs
  have s4 (I : Finset (Fin p)) (hi : I.card ≤ order n p) :
      ContDiffAt ℝ ∞ (fun x => fourSheet P n q a x I) x₀ := by
    simp only [fourSheet,truncateAt,hi,if_true]
    apply ContDiffAt.sum
    intro t _
    exact ((u I hi _).div_const _).mul ((smooth_add P n _).contDiffAt.div_const _)
  have s6 (I : Finset (Fin p)) (hi : I.card ≤ order n p) :
      ContDiffAt ℝ ∞ (fun x => pairedSheet P n q a x I) x₀ := by
    simp only [pairedSheet,truncateAt,hi,if_true]
    apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.sum
    intro t _
    exact ((u I hi _).div_const _).mul (((smooth_add P n _).contDiffAt.mul
      (smooth_add P n _).contDiffAt).div_const _)
  have b := Sheets.add d x₀ k (smooth_tally (F:=fourSheet P n q a) s4)
    (smooth_tally (F:=pairedSheet P n q a) s6)
  refine b.trans ?_
  simp only [sheetTotal,sheetCharge,sum_add_distrib]
  exact add_le_add (Sheets.tally_bound d x₀ k (F:=fourSheet P n q a) s4)
    (Sheets.tally_bound d x₀ k (F:=pairedSheet P n q a) s6)

theorem origin_correction_of_sheets [NeZero m] (eq : scatter P n 0 = gram D)
    (h : Central n D q η T a) (loc : Location n p q T)
    (val : |correctionAt P n q a 0| ≤ 1) (ha : 0 ≤ A) (org : OriginSheets P n q a A) :
    OriginCorrection P n q a (1+T*A) := by
  let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
  have tot := (mul_le_mul_of_nonneg_left (positive_of_sheets eq h d 2)
    (sqrt_nonneg (Dsize n p))).trans org
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tq : q ≤ √(Dsize n p) * T := by
    have tp := zero_lt_one.trans_le loc.Ap
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt dp.le]
    exact loc.up.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ loc.Ap (by decide)) dp.le)
  have u : A ≤ 1+T*A := (le_mul_of_one_le_left ha loc.Ap).trans
    (le_add_of_nonneg_left zero_le_one)
  constructor
  · rw [Sheets.split d 0 2]
    refine add_le_add val (le_of_mul_le_mul_left ?_ (sqrt_pos.2 dp))
    rw [←mul_assoc]
    exact tot.trans (mul_le_mul_of_nonneg_right tq ha)
  · have e : positiveCost d 0 2 (correctionAt P n q a) =
        ∑ i,d.cost 0 2 true (along (d.axis i) (correctionAt P n q a)) := by
      simp [positiveCost,d,slotFrame]
    rw [e] at tot
    exact tot.trans (mul_le_mul_of_nonneg_left u loc.sp.le)

end Observed
end Cubic
end Osc
end HD44.Six
