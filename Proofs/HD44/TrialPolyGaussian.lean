import HD44.TrialPolyTransport
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

theorem energy_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun x : Pair n => energy (backward x)) := by
  have c (i j : Fin n) : ContDiff ℝ ∞ (fun x : Pair n => backward x i j) := by
    have h : ContDiff ℝ ∞ (fun x : Pair n => (x.2-x.1) (i,j)) :=
      (contDiff_apply ℝ ℝ (i,j)).comp (contDiff_snd.sub contDiff_fst)
    exact (contDiff_const.add h).add h
  rw [contDiff_pi]
  intro a
  exact (contDiff_const.sub (ContDiff.sum fun i _ => (c i a.1).mul (c i a.2))).div_const _

theorem energy_zero (n : ℕ) : energy (backward (0:Pair n)) = 0 := by
  funext a
  simp [energy,backward,mat,Matrix.one_apply,eq_comm]

theorem pot_zero (n : ℕ) : pot (Set.univ : Set (Vec n)) 0 = 1 := by
  simp [pot,Laplace.transform,Laplace.val]

def relative (S : Set (Vec n)) (z : Pair n) :=
  pot S (energy (backward z)) / pot Set.univ (energy (backward z))

theorem relative_smooth {S : Set (Vec n)} (hs : MeasurableSet S) :
    ContDiffAt ℝ ∞ (relative S) 0 := by
  have c : ContDiffAt ℝ ∞ (fun x : Pair n => energy (backward x)) 0 :=
    (energy_smooth n).contDiffAt
  have sm {A : Set (Vec n)} (ha : MeasurableSet A) :
      ContDiffAt ℝ ∞ (fun x : Pair n => pot A (energy (backward x))) 0 := by
    have b : ContDiffAt ℝ ∞ (pot A) (energy (backward (0:Pair n))) := by
      rw [energy_zero]
      exact pot_smooth ha
    exact ContDiffAt.comp (g := pot A) 0 b c
  exact (sm hs).div (sm MeasurableSet.univ) (by simp [energy_zero,pot_zero])

end HD44.Six.Counts.SparseRank.TrialPoly
