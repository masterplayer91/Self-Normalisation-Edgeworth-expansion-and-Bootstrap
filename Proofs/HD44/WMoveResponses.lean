import HD44.SComplete
import HD44.RBlockCostsObservedGram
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
open Osc.Cubic.Observed
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} [NeZero n] [NeZero p] {D : Rows p p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {q η T α M κ K β ρ δ A B C : ℝ} {x₀ : Slot p → ℝ}

theorem move_response (ey : gram (trim Y) = gram D)
    (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (q a : ℝ) (I : Finset (Fin p)) :
    response n (trim Y) q a I = (fun z => restrictGraph
      (Implicit.branch P n q a) (Canon.gauss P n false I) (x₀,z)) := by
  rw [←response_gram,ey,←eq]
  rfl

theorem move_diag (ey : gram (trim Y) = gram D)
    (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (q a : ℝ) (I : Finset (Fin p)) :
    liftDiag (trim Y) q a I = (fun z => restrictGraph
      (Implicit.branch P n q a) (Canon.gauss P n true I) (x₀,z)) := by
  funext z
  let E := aug (trim Y) z.1 z.2
  have h : Osc.Cubic.Observed.append (gram (trim Y)) z = gram E := by
    funext i j
    simp [E,Osc.Cubic.Observed.append,aug,extended_gram]
  have g := mask_rows (I:=I) (D:=(localRows (gram E) I).2) (E:=E) (local_spec E I)
  have gh (r : ℝ) : hits (localRows (gram E) I).2 r I = hits E r I :=
    (minor_hits _ I r).symm.trans ((congrFun (hits_gram g r) I).trans (minor_hits E I r))
  let f := fun Q : CovArray p => hits (localRows Q I).2 (levelAt n Q q a) I
  change hits E (cut n E q a) I = f (Osc.Cubic.Observed.append (Osc.Cubic.Observed.scatter P n x₀) z)
  rw [eq,←ey,h]
  unfold f
  rw [level_gram,gh]

end HD44.Six.Counts.SparseRank.Tilt.Jet
