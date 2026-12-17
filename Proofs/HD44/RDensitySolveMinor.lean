import HD44.RLiftControl
import HD44.BandVolume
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


/-- Orthant signs act isometrically on the selected coordinates. Solve
the unsigned principal system for the signed target, then sign back. -/
theorem solve_matrix (kp : 0 < κ) (sy : Q.IsHermitian) (el : elliptic Q (κ/2))
    (I : Finset (Fin p)) (hs : ∀ i ∈ I, |s i| = 1) (x : I → ℝ) :
    ∃ θ : Vec p, On θ I ∧
      (∀ i ∈ I, (∑ j, (s i * Q i j * s j) * θ j) = extendI I x i) ∧
      ∑ j, θ j^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := by
  have sq (i : I) : s i ^ 2 = 1 := by rw [←sq_abs,hs i i.property,one_pow]
  let y : Vec p := fun i => s i * extendI I x i
  have hy (i : I) : y i = s i * x i := by simp [y,extendI,i.property]
  obtain ⟨U,hu⟩ := (Tilt.principal (full_pd (half_pos kp) sy el) I).isUnit
  let z : I → ℝ := (↑(U⁻¹) : Matrix I I ℝ).mulVec (fun i : I => y i)
  have sol (i : I) : (∑ j : I, Q i j * z j) = y i := by
    have h : (Q.submatrix (fun i : I => i.val) (fun i : I => i.val)).mulVec z =
        (fun j : I => y j) := by
      unfold z
      rw [mulVec_mulVec,←hu,Units.mul_inv,one_mulVec]
    exact congrFun h i
  let θ := extendI I (fun i => s i*z i)
  have ht (i : I) : θ i = s i * z i := by simp [θ,extendI,i.property]
  have supp : On θ I := by intro i hi; simp [θ,extendI,hi]
  have restrict (f : Fin p → ℝ) (hf : ∀ i, i ∉ I → f i = 0) :
      (∑ i,f i) = ∑ i : I,f i := by
    rw [show (∑ i,f i) = ∑ i ∈ I,f i from
      (sum_subset (subset_univ I) (fun i _ hi => hf i hi)).symm,
      ←Finset.sum_attach I f, Finset.attach_eq_univ]
  refine ⟨θ,supp,?_,?_⟩
  · intro i hi
    let l : I := ⟨i,hi⟩
    rw [restrict _ (fun j hj => by rw [supp j hj,mul_zero])]
    calc
      _ = s l * ∑ j : I, Q l j * z j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [ht]
        change s l * Q l j * s j * (s j*z j) = _
        rw [show s l * Q l j * s j * (s j*z j) =
          s l * (Q l j * z j) * s j^2 by ring,sq j,mul_one]
      _ = extendI I x i := by
        rw [sol,hy,←mul_assoc,←pow_two,sq,one_mul]
        simp [l,extendI,hi]
  · have h := (mul_le_mul_of_nonneg_left (minor_pairing el I z sol) (half_pos kp).le).trans
      (minor_cost (half_pos kp) el I z sol)
    rw [restrict _ (fun j hj => by simp [supp j hj])]
    simp only [hy,mul_pow,sq,one_mul] at h
    simp only [ht,mul_pow,sq,one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg (2/κ)))
    exact le_of_eq (by field_simp;ring)

end HD44.Six.Counts.SparseRank.Tiles
