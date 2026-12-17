import HD44.WMoveTensor
import HD44.WMoveRad
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
open Osc.Cubic.Observed
open TrialPoly (pulse)
variable [NeZero n] [NeZero p]
variable {D : Rows p p} {x₀ : Slot p → ℝ} {j : Fin p} {a t s H J b r : ℝ}
  {W : Weights p C} {L : Fin k → Fin p → Params p} {diag : Bool}

/-- Moving the fitted correction between two padded levels costs the
local quadratic budget. The comparison base is independent of the invoice
scale A and the allowed displacement factor J. -/
theorem fit_move (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a) (pt : padded η t)
    (ap : 1 ≤ A) (ba : moveBase η M K T κ ≤ A) (we : W.w = invoice F q A)
    {ν : ProbabilityMeasure ℝ} (hv : ν = Wild45.W₁ ∨ ν = Wild45.W₂)
    (ne : I.Nonempty) (hi : I.card ≤ order n p) (jn : 0 ≤ J)
    (dist : |t-a| ≤ J * √(budget n 0 W Y)) :
    |fitJet Y q t (Wild45.raw ν 4) I - fitJet Y q a (Wild45.raw ν 4) I| ≤
      J * movePrice η M K T κ ^ I.card *
        (budget n 0 W Y + ∑ j ∈ I,columnCost Y j) * joint (table F q) I := by
  obtain ⟨D,x₀,ey,eq,cl,h,nl,lift⟩ := move_chart mn ep kp ku law loc lo rs design
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have data : MoveData P F W Y D x₀ q η M K T κ β ρ A :=
    ⟨mn,ep,kp,ku,law,fac,loc,reg,ap,ba,we,ey,eq,cl,h,nl,lift⟩
  have en := from_design law.std mn design reg.small (reg.cap.trans (by norm_num))
  have ha := fitted_central mn ep kp ku law loc lo rs design pa
  have ht := fitted_central mn ep kp ku law loc lo rs design pt
  obtain ⟨u,v⟩ := data.move_tensors pa pt ne hi hv
  have bn : 0 ≤ moveCoefficient η M K T κ := zero_le_one.trans (le_max_left _ _)
  exact transfer_of_tensors en ha ht hi ne jn bn dist u v

end HD44.Six.Counts.SparseRank.Tilt.Jet
