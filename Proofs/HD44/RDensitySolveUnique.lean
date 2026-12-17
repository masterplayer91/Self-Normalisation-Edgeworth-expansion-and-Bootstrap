import HD44.RDensitySolve
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}

open Matrix
open Uniform.Cubic (On extendI)
open Tilt.Jet (minor_cost minor_pairing)
variable [NeZero p] [NeZero n] {s : Vec p} {Q : Mat p}


/-- The signed principal system is injective on vectors supported on I.
The matrix may be replaced away from the selected principal block. -/
theorem signed_unique (kp : 0 < κ) (el : elliptic Q (κ/2))
    (hs : ∀ i ∈ I, |s i| = 1) {u v : Vec p}
    (hu : On u I) (hv : On v I)
    (eq : ∀ i ∈ I, (∑ j, (s i * Q i j * s j) * u j) =
      ∑ j, (s i * Q i j * s j) * v j) : u = v := by
  let y : Vec p := fun j => s j * (u j-v j)
  have nz (i) (hi : i ∈ I) : s i ≠ 0 := by
    exact abs_pos.mp (by rw [hs i hi]; exact one_pos)
  have en : Winner.dot y (Q.mulVec y) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ I
    · have ez : s i * Q.mulVec y i = 0 := by
        have e := sub_eq_zero.mpr (eq i hi)
        refine Eq.trans ?_ e
        rw [←sum_sub_distrib]
        simp only [mulVec,dotProduct,mul_sum]
        exact sum_congr rfl fun j _ => by dsimp only [y];ring
      rw [(mul_eq_zero.mp ez).resolve_left (nz i hi),mul_zero]
    · simp [y,hu i hi,hv i hi]
  have h := el y
  rw [en] at h
  have nn : Winner.dot y y ≤ 0 := nonpos_of_mul_nonpos_right h (half_pos kp)
  funext i
  by_cases hi : i ∈ I
  · have b : y i * y i ≤ 0 :=
      (single_le_sum (f:=fun j => y j * y j) (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans nn
    have e : y i = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (nz i hi))
  · rw [hu i hi,hv i hi]

end HD44.Six.Counts.SparseRank.Tiles
