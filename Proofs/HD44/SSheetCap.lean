import HD44.SSheetProduct
import HD44.SCommon
import HD44.RInterOutputAxis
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

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}
variable {δ L r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
variable {f g : E → ℝ} {z : E}

variable {s v : ℝ} {Y : Rows n p} {l : Fin p}
open TrialPoly (pulse)

/-- Bounds on exactly the moments multiplying the two differentiated tensors. -/
def SlotCap (P : RowLaw p) (n : ℕ) [NeZero n] (x : Slot p → ℝ) :=
  (∀ t, |coord4 P n x t| ≤ 4) ∧
  (∀ i j k, |addCenter P n x (.third i j k)| ≤ 4)

theorem slotCap_origin (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (reg : Regime n p M κ) : SlotCap P n 0 := by
  have u (s : Slot p) : |addCenter P n 0 s| ≤ 4 := by
    rw [addCenter,Pi.zero_apply,add_zero]
    exact (shift_width mn mom reg.small s).trans (reg.cap.trans (by norm_num))
  exact ⟨fun _ => u _, fun _ _ _ => u _⟩

theorem slotCap_line (reg : Correction.Regular P M Y) (mom : Sixth (P:Measure (Vec p)) M)
    (hv : v ∈ unitSeg) : SlotCap P n (v • centered P Y) := by
  constructor
  · intro t
    exact (coord4_bound reg mom hv t).trans (by linarith only [reg.width])
  · intro i j k
    apply (coord3_bound reg mom hv i j k).trans
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith only [reg.width]

def sheetPrice : ℝ := 810000
theorem sheetPrice_one : 1 ≤ sheetPrice := by norm_num [sheetPrice]

namespace Sheet

lemma along_slot (P : RowLaw p) (n : ℕ) [NeZero n] (s i : Slot p) :
    along (TrialPoly.basisVec i) (fun y => addCenter P n y s) =
      (fun _ => if i=s then (1:ℝ) else 0) := by
  funext y
  let L : (Slot p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
  change fderiv ℝ (fun x => delta P n s + L x) y (TrialPoly.basisVec i) = _
  rw [fderiv_const_add,L.hasFDerivAt.fderiv]
  rfl

lemma slot_cost (P : RowLaw p) (n : ℕ) [NeZero n] (x : Slot p → ℝ) (l : Fin p)
    (sn : 0 ≤ s) (u : Slot p) (b : Bool) :
    let d := slotFrame (mark l s) (mark_nn l sn)
    d.cost x 4 b (fun y => addCenter P n y u) = |addCenter P n x u| + 1 + d.fee b u := by
  let d := slotFrame (mark l s) (mark_nn l sn)
  change d.cost x (3+1) b (fun y => addCenter P n y u) = _
  have h (i : Slot p) :
      along (d.axis i) (fun y => addCenter P n y u) = (fun _ => if i=u then (1:ℝ) else 0) :=
    along_slot P n u i
  rw [Jet.Frame.cost]
  simp only [h,TrialPoly.constant_cost]
  simp [apply_ite abs, mul_ite, sum_add_distrib, add_assoc, d]

end Sheet

end HD44.Six.Osc.Cubic.Observed.Canon
