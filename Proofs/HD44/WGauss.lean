import HD44.WGaussThrough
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



open Gauss
def gaussCost : ℝ := exp 1 * √(2*Real.pi)

theorem gaussCost_pos : 0 < gaussCost := by unfold gaussCost; positivity

/-- The signed Gaussian reference mass dominates its unnormalized saddle weight.
Invertibility of the selected covariance follows from the global solvability
hypothesis. Only the selected diagonal variances need a size bound. -/
theorem gauss_weight (std : standardRows P) (cl : closeGram P M 4 (trim Y))
    (small : widthGram n p M 4 ≤ 1/2) (hs : ∀ i ∈ I, |s i| = 1)
    (e : (I → ℝ) → ℝ)
    (he : ∀ x, ∃ θ : Vec p, On θ I ∧ Through Y I s θ (extendI I x) ∧
      e x = ∑ i,θ i*extendI I x i) (t : Vec p) :
    Measurable (fun x => exp (-e x/2)) ∧
    Integrable (fun x => exp (-e x/2)) volume ∧
    (∫ x in Uniform.Cubic.orthant I t, exp (-e x/2)) ≤
      gaussCost ^ I.card * (freq n).real {z | ∀ i ∈ I,t i < s i*(∑ l,z l*trim Y l i)/√(n:ℝ)} := by
  let A := signedMap Y I s
  have pa : (A * Aᵀ).PosSemidef := by
    constructor
    · change (A * Aᵀ)ᴴ = _
      simp
    · intro x
      rw [←mulVec_mulVec,dotProduct_mulVec]
      simp only [Pi.star_apply,star_trivial,mulVec_transpose]
      change 0 ≤ (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
      exact sum_nonneg fun _ _ => mul_self_nonneg _
  have sur : Function.Surjective (A * Aᵀ).mulVec := by
    intro x
    obtain ⟨θ,ht,th,_⟩ := he x
    exact ⟨_,cov_through ht th⟩
  obtain ⟨R,eq,ru,bd⟩ := square_factor pa sur (cov_diag std cl small hs)
  have en := energy_factor ru eq e he
  refine ⟨((energy_meas ru en).neg.div_const 2).exp,weight_integrable ru en,?_⟩
  have m := Uniform.Cubic.orthant_meas I t
  rw [transported ru en m,law_mass R A eq m]
  have w : {z | A *ᵥ z ∈ Uniform.Cubic.orthant I t} =
      {z : Vec n | ∀ i ∈ I,t i < s i*(∑ l,z l*trim Y l i)/√(n:ℝ)} := by
    ext z
    simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,A,projection]
    exact Subtype.forall
  rw [w,gaussCost,mul_pow,←Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bd (by positivity)) measureReal_nonneg

end HD44.Six.Counts.SparseRank.Tiles
