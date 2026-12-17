import HD44.XTailMatch
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open Osc.Retain
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}


/-- It suffices to compare the signed real low-frequency integrals on
the central ball, leaving one quarter of the absolute block error. -/
theorem observed_of_mass (kp : 0 < κ) (h : ObservedMassBounds η M κ K b ρ) :
    ObservedLowBounds η M κ K b ρ := by
  let T := locationCost η K
  intro A ap
  obtain ⟨H,⟨c,L,G,cp,room,hg,bound⟩,tail⟩ :=
    ((h A ap).and (Tiles.observed_tail M K (massCost T κ + 5))).exists
  have ln := (show 0 ≤ spatialScale κ H by unfold spatialScale; positivity).trans room
  refine ⟨c,L,G,cp,ln,(Tiles.bill_nn ..).trans hg,?_⟩
  intro J jp R rn
  obtain ⟨τ₀,tp₀,fee⟩ := tail A R T J rn jp
  refine (bound J jp R rn).mono ?_
  rintro B ⟨τ₁,tp₁,main⟩
  refine ⟨min τ₀ τ₁,lt_min tp₀ tp₁,?_⟩
  intro n p _ _ rate rs P law a ac q loc lo pos F fac f rd I ne io
  dsimp only
  intro r hr
  obtain ⟨r₀,r₁⟩ := lt_min_iff.mp rate
  have bd := fee n p r₀ law loc rd ne io (fun j => baseLevel P n q a j+r)
  rw [neg_mul] at bd
  exact local_of_lowMass kp law room hg rd ne io bd
    (main n p r₁ rs P law a ac q loc lo pos F fac f rd I ne io r hr)

end HD44.Six.Counts.SparseRank.Pop
