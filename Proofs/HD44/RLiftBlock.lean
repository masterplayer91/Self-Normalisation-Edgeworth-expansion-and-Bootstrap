import HD44.RLiftDef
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
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

open Matrix
open Winner (dot)

variable {Q : Mat p}

/-- Ellipticity passes to the principal submatrix without a loss depending
on its cardinality. -/
theorem minor_pairing (el : elliptic Q κ) (I : Finset (Fin p)) (z : I → ℝ)
    (hz : ∀ i : I, (∑ j : I, Q i j * z j) = x i) :
    κ * (∑ i : I, z i ^ 2) ≤ ∑ i : I, z i * x i := by
  let y := fun i => if hi : i ∈ I then z ⟨i,hi⟩ else 0
  have hy (i : I) : y i = z i := dif_pos i.property
  have pair (v : Vec p) : dot y v = ∑ i : I,z i * v i := by
    have h : dot y v = ∑ i ∈ I, y i * v i := by
      symm
      refine sum_subset (subset_univ I) ?_
      intro i _ hi
      simp [y,hi]
    rw [h,← Finset.sum_attach I (fun j => y j * v j), Finset.attach_eq_univ]
    simp only [hy]
  have sol (i : I) : Q.mulVec y i = x i := by
    rw [←hz i]
    have h : Q.mulVec y i = dot y (Q i) := by
      simp only [mulVec,dotProduct,dot,mul_comm]
    rw [h,pair]
    simp only [mul_comm]
  have g := el y
  simp only [pair,hy,sol,←sq] at g
  exact g

theorem minor_cost (kp : 0 < κ) (el : elliptic Q κ)
    (I : Finset (Fin p)) (z : I → ℝ)
    (hz : ∀ i : I, (∑ j : I, Q i j * z j) = x i) :
    κ * (∑ i : I, z i * x i) ≤ ∑ i : I, x i ^ 2 := by
  have g := mul_le_mul_of_nonneg_left (minor_pairing el I z hz) kp.le
  have h : 0 ≤ ∑ i : I, (κ^2*(z i)^2-2*κ*(z i*x i)+(x i)^2) := by
    exact sum_nonneg fun i _ => by nlinarith only [sq_nonneg (κ*z i-x i)]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum] at h
  linarith only [g,h]

end HD44.Six.Counts.SparseRank.Tilt.Jet
