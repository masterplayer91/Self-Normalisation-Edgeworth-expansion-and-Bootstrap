import HD44.LaplaceKernel
import HD44.TrialPolyCenter
import HD44.TrialPolyHorizontal
import HD44.KernelTarget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open HD44.Six.Uniform.Cubic (LowComparison UniformFitReduction)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} {q t M S B C α A η κ δ T s K b ρ J τ L c₀ : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ω : Weights p C} {ν : ProbabilityMeasure ℝ}
variable {F : Mat p}

def center (Y : Rows n p) (ω : Weights p C) (q t S M s : ℝ) (j : Fin p) :=
  boundAt (trim Y) q t j+s*columnShift Y q (trialCost S M) (budget n 0 ω Y) j

def Comparison (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (ω : Weights p C) (q α t A M S T κ s J L c₀ : ℝ) :=
  LowComparison Y (labels p) (coefficients n (chart Y q t)) (center Y ω q t S M s)
    ν F q A T κ (budget n 0 ω Y) (columnCost Y) (fittedApprox ν Y q α t) J L c₀

theorem trial_from_low
    (red : UniformFitReduction M κ K B T L c₀ (levelFloor T/4) J τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K) (sn : 0 ≤ S)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ)
    (ap : 1 ≤ A) (we : ω.w = invoice F q A) (ok : good P M 1 δ ω Y)
    (ds : δ ≤ shiftLimit T (trialCost S M)) (pa : padded η t) (ss : |s| ≤ 1)
    (hv : ν = Wild45.W₁ ∨ ν = Wild45.W₂)
    (cb : ∀ j, ∀ k : ℕ,1 ≤ k → k ≤ 3 →
      √(Dsize n p) * horizontalBudget Y q t η T j 0 k ≤ B)
    (reg : Regular P M Y)
    (bd : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∀ v ∈ unitSeg, ∀ l : Fin p,∀ a : ℝ,∀ ha : 0 ≤ a,
      a * (ω.w l + if l=j then 1 else 0) ≤ 1 →
      q * budgetAt Y q t η T j (v • direction Y ξ) 4 (marking covar l a)
        (marking_nn covar l ha) ≤ S)
    (comp : Comparison ν Y F ω q α t A M S T κ s J L c₀) :
    Nonempty (TrialKernel ν Y F ω q α t A M S T κ s) := by
  refine ⟨⟨polynomial Y q t,poly_meas Y q t,budget_trial mn ep kp ku law loc lo rs pa reg bd,?_⟩⟩
  have mass := horizontal_coef (Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa) cb
  rw [moved_eq]
  have hn : 0 ≤ trialCost S M := by unfold trialCost slotC; positivity
  have base := center_lower mn ep kp ku law loc lo rs hn (invoice_dom ap we) ok ds pa ss
  exact red n p rate P Y law.std law.spec ok.1 ν hv q loc (Term p) (labels p)
    (coefficients n (chart Y q t)) (coeff_mass mass) _ base F A _ _ _ comp

end HD44.Six.Counts.SparseRank.TrialPoly
