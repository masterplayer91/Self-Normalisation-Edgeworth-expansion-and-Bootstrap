import HD44.SCorrectionDef
import HD44.RBlockRescale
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

/-- Apply one chart estimate twice. The zero frame supplies the origin estimate,
while the line estimate uses a single marked coordinate and the invoice bound. -/
theorem minor_of_sheets (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (hb : 1 ≤ B)
    (ba : Jet.Frame.tenPrice B * fittedBase M T κ ≤ A) (ap : 1 ≤ A)
    (we : W.w = Counts.SparseRank.invoice F q A) (qn : 0 ≤ Q)
    (hf : SheetFinal η T (4/κ) B (Counts.price K T (Jet.Frame.tenPrice B*fittedBase M T κ)+1) Q) :
    MinorSheetBounds P n M q a η T δ W (Jet.Frame.tenPrice B) Q (√T*Q) := by
  have bn := zero_le_one.trans (Jet.Frame.tenPrice_one hb)
  intro D cl h I hi
  have nl := TrialPoly.chart_lower law.std reg cl
  have lift := fun J hj => controlled_chart mn kp law reg cl (I:=J) hj
  constructor
  · intro eq
    have paid := obs_payment_zero mn kp ku law fac loc reg cl h bn
    have paid' := paid
    rw [←pulse_zero (0:Fin p)] at paid'
    have e := hf eq h loc nl lift (slotCap_origin mn law.mom reg)
      0 (le_refl 0) paid' (by decide : 2 ≤ 3) hi
    rw [slotFrame_zero,pulse_zero] at e
    exact e
  · intro Y ok v hv eq l s sn hw
    have paid := obs_payment mn kp ku law fac loc reg cl h bn ba ap we l sn hw
    have w := reg.cap.trans (by norm_num : (1:ℝ)/2 ≤ 1)
    have g : Correction.Regular P M Y := ⟨mn,ok.1,reg.small,reg.large,w,
      from_design law.std mn ok.1 reg.small w⟩
    have e := hf eq h loc nl lift (slotCap_line g law.mom hv)
      l sn paid (le_refl 3) hi
    refine line_conversion loc qn ?_ e
    unfold obsCharge
    have m : 0 ≤ ∑ i ∈ I, pulse l s i :=
      sum_nonneg fun _ _ => by unfold pulse;split <;> simp [sn]
    positivity

end HD44.Six.Osc.Cubic.Observed.Canon
