import HD44.SSheetCap
import HD44.SActiveCount
import HD44.RBlockObservedSheetBills
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open TrialPoly (pulse)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q M κ K η b ρ T A B C a R Q δ s : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}

/-- The two sheets are estimated on each individual chart. The marked
majorant is summed over all minors, including the empty minor. -/
def SheetFinal (η T b B' R Q : ℝ) : Prop :=
  ∀ {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
    {x₀ : Slot p → ℝ} {q a s : ℝ} {k : ℕ} {I : Finset (Fin p)},
    scatter P n x₀ = gram D → Central n D q η T a → Location n p q T →
    (∀ i, (n:ℝ)/2 ≤ gram D i i) →
    (∀ J : Finset (Fin p), J.card ≤ order n p → Nonempty (Controlled D J b)) →
    SlotCap P n x₀ → ∀ l : Fin p, ∀ sn : 0 ≤ s,
    (∑ d ∈ Finset.range (order n p+1), ∑ J ∈ (univ : Finset (Fin p)).powersetCard d,
      obsCharge n D q a (Jet.Frame.tenPrice B') (pulse l s) J) ≤ R →
    k ≤ 3 → I.card ≤ order n p →
    √(Dsize n p) * sheetCharge P n q a (slotFrame (mark l s) (mark_nn l sn)) x₀ k I ≤
      q*Q * obsCharge n D q a (Jet.Frame.tenPrice B') (pulse l s) I

/-- At zero marking, the marked and unmarked frames agree exactly. -/
theorem slotFrame_zero (l : Fin p) :
    slotFrame (mark l 0) (mark_nn l le_rfl) =
      slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl) := by
  have e : mark l 0 = fun _ => 0 := by funext i; simp [mark]
  simp only [e]

theorem pulse_zero (l : Fin p) : pulse l 0 = fun _ => 0 := by
  funext i
  simp [pulse]

theorem line_conversion (loc : Location n p q T)
    {x H : ℝ} (qn : 0 ≤ Q) (hn : 0 ≤ H) (bound : √(Dsize n p)*x ≤ q*Q*H) :
    x ≤ (√T*Q)*H := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tn := zero_le_one.trans loc.Ap
  have hq : q ≤ √(Dsize n p) * √T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt dp.le,sq_sqrt tn,mul_comm]
    exact loc.up
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr dp)
  exact bound.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq qn) hn).trans_eq (by ring))

end HD44.Six.Osc.Cubic.Observed.Canon
