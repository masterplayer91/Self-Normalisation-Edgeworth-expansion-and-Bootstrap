import HD44.RDensityLocalKernel
import HD44.RLevelFaceTrial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (Labels)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ T V J q c₀ d₀ τ r : ℝ}
variable {I : Finset (Fin p)} {s θ d t e : Vec p} {F : Mat p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}


open TrialPoly
variable {t₀ α S η δ b ρ R₀ : ℝ} {W : Weights p C}

/-- Spatial input for the actual fitted polynomial. The deterministic
center includes the chosen sandwich displacement. -/
def SpatialTrial (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p) (W : Weights p C)
    (q α t A M S T κ s J L G c₀ : ℝ) :=
  SpatialLow Y (TrialPoly.labels p) (coefficients n (TrialPoly.chart Y q t))
    (center Y W q t S M s) ν F q A T κ (HD44.budget n 0 W Y)
    (columnCost Y) (fittedApprox ν Y q α t) J L G c₀

theorem trial_from_spatial
    (red : SpatialReduction M κ K R₀ T L G c₀ (levelFloor T/4) J τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t₀)
    (ok : good P M 1 δ W Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (sb : SegmentBlocks Y (trim Y) 0 q t₀ B) (cb : CenterBlocks Y (trim Y) q t₀ B)
    (seg : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ v ∈ unitSeg,
      SegmentBlocks Y (interpolate Y ξ v) (v • direction Y ξ) q t₀ B)
    (rc : fittedCenterPrice η T (Counts.price K T (B*fittedBase M T κ)+1) ≤ R₀)
    (fs : fittedFourthPrice η T (Counts.price K T (B*fittedBase M T κ)+1) ≤ S)
    (sn : 0 ≤ S) (ds : δ ≤ shiftLimit T (trialCost S M)) (ss : |σ| ≤ 1)
    (hv : ν = W₁ ∨ ν = W₂)
    (comp : SpatialTrial ν Y F W q α t₀ A M S T κ σ J L G c₀) :
    Nonempty (TrialKernel ν Y F W q α t₀ A M S T κ σ) := by
  have raw := paid_center mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb
  have fourth := paid_fourth mn ep kp ku law fac loc lo rs rl pa ok bn ba ap we seg
  have h := output_center_budget mn ep kp ku law loc lo rs pa ok
    (add_nonneg (exp_pos _).le zero_le_one) raw.center
  have h4 := output_fourth_budget mn ep kp ku law loc lo rs rl pa ok fourth
  have reg := reg_of_limit mn ep law.std rl ok.1
  refine ⟨⟨polynomial Y q t₀,poly_meas Y q t₀,budget_trial mn ep kp ku law loc lo rs pa reg
    (fun ξ hw hz j v hv l a ha hu => (h4 ξ hw hz j v hv l a ha hu).trans fs),?_⟩⟩
  have m := horizontal_coef (Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa)
    (fun j k hk hu => (h j k hk hu).trans rc)
  rw [moved_eq]
  have hn : 0 ≤ trialCost S M := by unfold trialCost slotC; positivity
  have base := center_lower mn ep kp ku law loc lo rs hn (invoice_dom ap we) ok ds pa ss
  have step := red n p rate P Y law.std law.spec ok.1 ν hv q loc (TrialPoly.Term p) (TrialPoly.labels p)
    (coefficients n (TrialPoly.chart Y q t₀)) (coeff_mass m) _ base F A (HD44.budget n 0 W Y)
    (columnCost Y) (fittedApprox ν Y q α t₀)
  exact step.2 (step.1 comp)

end HD44.Six.Counts.SparseRank.Tiles
