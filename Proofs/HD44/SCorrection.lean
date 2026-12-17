import HD44.SCorrectionMinor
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

/-- Choose the exponential base before the invoice reserve. The summability
constant is independent of the sample size, the dimension and the reserve. -/
theorem correction_of_sheets (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (hb : 1 ≤ B)
    (hf : ∀ R : ℝ, 1 ≤ R → ∃ Q, 0 ≤ Q ∧ SheetFinal η (locationCost η K) (4/κ) B R Q) :
    CorrectionDerivativeBounds η M κ K b ρ := by
  let T := locationCost η K
  let Z := Jet.Frame.tenPrice B
  let R := Counts.price K T (Z*fittedBase M T κ) + 1
  have ro : 1 ≤ R := le_add_of_nonneg_left (Real.exp_nonneg _)
  obtain ⟨Q,qn,hq⟩ := hf R ro
  apply correction_bounds_of_minors ep mn kp ku
  refine ⟨Z,zero_le_one.trans (Jet.Frame.tenPrice_one hb),?_⟩
  filter_upwards [eventually_ge_atTop (Z*fittedBase M T κ),eventually_ge_atTop (1:ℝ)]
    with A ba ap
  refine ⟨Q,qn,√T*Q,mul_nonneg (sqrt_nonneg _) qn,Eventually.of_forall fun δ =>
    ⟨1,zero_lt_one,?_⟩⟩
  intro n p _ _ _ rs P law a _ q loc _ _ F fac W we
  have reg := regime mn kp (lt_min_iff.mp rs).1
  exact minor_of_sheets mn kp ku law fac loc reg hb ba ap we qn hq

end HD44.Six.Osc.Cubic.Observed.Canon
