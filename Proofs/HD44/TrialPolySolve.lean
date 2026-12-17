import HD44.TrialPolyFactor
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

variable {z : Pair n} {d : Arr n}

theorem solves_inverse (hz : sys z = (d,0)) : backward z * forward z = 1 := by
  have e : mat z.2 + (mat (z.2-z.1) * mat z.1 + mat (z.2-z.1) * mat z.1) = 0 := by
    ext i j
    have h : z.2 (i,j) + (∑ k, (2*(z.2 (i,k)-z.1 (i,k))) * z.1 (k,j)) = 0 :=
      congrFun (congrArg Prod.snd hz) (i,j)
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.zero_apply,mat,Matrix.of_apply,
      Pi.sub_apply]
    simp only [mul_assoc,← mul_sum] at h
    linarith
  have sub : mat (z.2-z.1) = mat z.2 - mat z.1 := rfl
  rw [sub] at e
  have t := congrArg (fun w => (1:Square n) + w + w) e
  simp only [add_zero] at t
  rw [forward,backward,sub]
  exact Eq.trans (by noncomm_ring) t

theorem solves_cov (hz : sys z = (d,0)) (sym : ∀ i j,d (i,j) = d (j,i)) :
    forward z * (forward z)ᵀ = 1 + 4 • mat d := by
  have h (i j) : (mat z.1) i j + (mat z.1 * (mat z.1)ᵀ) i j = d (i,j) :=
    congrFun (congrArg Prod.fst hz) (i,j)
  have a : (mat z.1)ᵀ = mat z.1 := by
    ext i j
    have b : (mat z.1 * (mat z.1)ᵀ) i j = (mat z.1 * (mat z.1)ᵀ) j i := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [Matrix.transpose_apply]
    linarith [h i j,h j i,sym i j]
  have m : mat d = mat z.1 + mat z.1 * (mat z.1)ᵀ := by ext i j;exact (h i j).symm
  rw [forward,m,Matrix.transpose_add,Matrix.transpose_add,Matrix.transpose_one,a]
  noncomm_ring

end HD44.Six.Counts.SparseRank.TrialPoly
