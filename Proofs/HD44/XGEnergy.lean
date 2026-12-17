import HD44.XGDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles.Gauss (restrict cov_energy square_factor frequency_energy)
def signedMap (F : Mat p) (I : Finset (Fin p)) (s : Vec p) : Matrix I (Fin p) ℝ :=
  Matrix.of fun i j => s i * F i j

theorem projection (F : Mat p) (I : Finset (Fin p)) (s z : Vec p) (i : I) :
    (signedMap F I s *ᵥ z) i = s i * (∑ l,z l * rowsOf F l i) := by
  rw [mulVec,dotProduct,mul_sum]
  apply sum_congr rfl; intro j _
  simp only [signedMap,of_apply,rowsOf]
  ring

theorem cov_entry (fac : Factor P F) (I : Finset (Fin p)) (s : Vec p) (i j : I) :
    (signedMap F I s * (signedMap F I s)ᵀ) i j =
      s i * correl P i j * s j := by
  rw [Matrix.mul_apply,←fac,mul_sum,sum_mul]
  apply sum_congr rfl;intro k _
  simp only [signedMap,of_apply,transpose_apply]
  ring

theorem cov_diag (std : standardRows P) (fac : Factor P F)
    (hs : ∀ i ∈ I, |s i| = 1) (i : I) :
    (signedMap F I s * (signedMap F I s)ᵀ) i i ≤ 2 := by
  rw [cov_entry fac,(std i).2,mul_one,←sq,←sq_abs,hs i i.property]
  norm_num

theorem cov_through (fac : Factor P F) (ht : On θ I)
    (th : Through P I s θ (extendI I x)) :
    (signedMap F I s * (signedMap F I s)ᵀ) *ᵥ (fun j : I => θ j) = x := by
  funext i
  have hh := th i i.property
  rw [restrict I _ (fun j hj => by simp [ht j hj])] at hh
  simpa only [mulVec,dotProduct,cov_entry fac,extendI,i.property,dif_pos] using hh

theorem energy_factor (fac : Factor P F) {R : Matrix I I ℝ} (ru : IsUnit R)
    (eq : R * Rᵀ = signedMap F I s * (signedMap F I s)ᵀ)
    (e : (I → ℝ) → ℝ)
    (he : ∀ x, ∃ θ : Vec p, On θ I ∧ Through P I s θ (extendI I x) ∧
      e x = ∑ i,θ i * extendI I x i) (z : I → ℝ) :
    e (R *ᵥ z) = ∑ i,z i^2 := by
  obtain ⟨θ,ht,th,c⟩ := he (R *ᵥ z)
  have sol := cov_through fac ht th
  rw [←eq,←mulVec_mulVec] at sol
  have uniq := mulVec_injective_iff_isUnit.mpr ru sol
  rw [c,cov_energy ht,dotProduct_mulVec,←mulVec_transpose,uniq]
  simp only [dotProduct,pow_two]

theorem freq_quad (fac : Factor P F) (s : Vec p) (v : I → ℝ) :
    quadratic P (signDir s (extendI I v)) = ∑ l,(∑ j : I,signedMap F I s j l * v j)^2 := by
  rw [frequency_energy,quadratic,restrict I _ (fun i hi => by simp [signDir,extendI,hi])]
  apply sum_congr rfl
  intro i _
  rw [restrict I _ (fun j hj => by simp [signDir,extendI,hj]),mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun j _ => by
    simp only [signDir,extendI,i.property,j.property,dif_pos,cov_entry fac]
    ring

theorem base_factor (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) :
    ∃ R : Matrix I I ℝ, IsUnit R ∧
      R * Rᵀ = signedMap F I (selectSigns I u) * (signedMap F I (selectSigns I u))ᵀ ∧
      |R.det| ≤ (exp 1)^Fintype.card I := by
  let A := signedMap F I (selectSigns I u)
  have pa : (A * Aᵀ).PosSemidef := by
    constructor
    · change (A * Aᵀ)ᴴ = _
      simp
    · intro x
      rw [←mulVec_mulVec,dotProduct_mulVec]
      simp only [Pi.star_apply,star_trivial,mulVec_transpose]
      change 0 ≤ (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
      exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hs : ∀ i ∈ I, |selectSigns I u i| = 1 := fun i _ => select_abs I u i
  have sur : Function.Surjective (A * Aᵀ).mulVec := by
    intro x
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I hs x
    exact ⟨_,cov_through fac ht th⟩
  obtain ⟨R,eq,ru,db⟩ := square_factor pa sur (cov_diag law.std fac hs)
  exact ⟨R,ru,eq,db⟩

end HD44.Six.Counts.SparseRank.Pop
