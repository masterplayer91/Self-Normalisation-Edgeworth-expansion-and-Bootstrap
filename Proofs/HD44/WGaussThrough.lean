import HD44.WGaussIntegral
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
open scoped Matrix
open Winner (freq)
variable [NeZero n] [NeZero p] {s t θ : Vec p} {ι ν : Type} [Fintype ι] [Fintype ν]

namespace Gauss


def signedMap (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) : Matrix I (Fin n) ℝ :=
  Matrix.of fun i j => s i * trim Y j i / √(n:ℝ)

theorem projection (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) (z : Vec n) (i : I) :
    (signedMap Y I s *ᵥ z) i = s i * (∑ l,z l*trim Y l i)/√(n:ℝ) := by
  rw [mulVec,dotProduct,mul_sum,sum_div]
  apply sum_congr rfl; intro j _
  simp only [signedMap,of_apply]
  ring

theorem cov_entry (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p) (i j : I) :
    (signedMap Y I s * (signedMap Y I s)ᵀ) i j =
      s i * gram (trim Y) i j / (n:ℝ) * s j := by
  rw [Matrix.mul_apply,gram,mul_sum,sum_div,sum_mul]
  apply sum_congr rfl;intro k _
  simp only [signedMap,of_apply,transpose_apply]
  rw [div_mul_div_comm,←pow_two,Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem cov_diag (std : standardRows P) (cl : closeGram P M 4 (trim Y))
    (small : widthGram n p M 4 ≤ 1/2) (hs : ∀ i ∈ I, |s i| = 1) (i : I) :
    (signedMap Y I s * (signedMap Y I s)ᵀ) i i ≤ 2 := by
  rw [cov_entry,show s i * gram (trim Y) i i / (n:ℝ) * s i =
    s i^2 * (gram (trim Y) i i / (n:ℝ)) by ring,
    ←sq_abs,hs i i.property,one_pow,one_mul]
  have d := cl i i
  rw [(std i).2] at d
  have z := (le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (d.trans small)
  linarith only [(abs_le.mp z).2]

theorem restrict (I : Finset (Fin p)) (f : Fin p → ℝ) (hf : ∀ i, i ∉ I → f i = 0) :
    (∑ i,f i) = ∑ i : I,f i := by
  rw [show (∑ i,f i) = ∑ i ∈ I,f i from
    (sum_subset (subset_univ I) (fun i _ hi => hf i hi)).symm,
    ←Finset.sum_attach I f,Finset.attach_eq_univ]

theorem cov_through {x : I → ℝ} (ht : On θ I)
    (th : Through Y I s θ (extendI I x)) :
    (signedMap Y I s * (signedMap Y I s)ᵀ) *ᵥ (fun j : I => θ j) = x := by
  funext i
  have h := th i i.property
  rw [restrict I _ (fun j hj => by simp [ht j hj])] at h
  simpa only [mulVec,dotProduct,cov_entry,extendI,i.property,dif_pos] using h

theorem cov_energy {x : I → ℝ} (ht : On θ I) :
    ∑ i, θ i * extendI I x i = (fun j : I => θ j) ⬝ᵥ x := by
  rw [restrict I _ (fun j hj => by simp [ht j hj])]
  apply sum_congr rfl;intro i _
  simp [extendI,i.property]

theorem energy_factor {R : Matrix I I ℝ} (ru : IsUnit R)
    (eq : R * Rᵀ = signedMap Y I s * (signedMap Y I s)ᵀ)
    (e : (I → ℝ) → ℝ)
    (he : ∀ x, ∃ θ : Vec p, On θ I ∧ Through Y I s θ (extendI I x) ∧
      e x = ∑ i,θ i * extendI I x i) (z : I → ℝ) :
    e (R *ᵥ z) = ∑ i,z i^2 := by
  obtain ⟨θ,ht,th,c⟩ := he (R *ᵥ z)
  have sol := cov_through ht th
  rw [←eq,←mulVec_mulVec] at sol
  have uniq := mulVec_injective_iff_isUnit.mpr ru sol
  rw [c,cov_energy ht,dotProduct_mulVec,←mulVec_transpose,uniq]
  simp only [dotProduct,pow_two]

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
