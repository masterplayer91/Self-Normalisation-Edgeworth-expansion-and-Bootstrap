import HD44.WPoint
import HD44.WGauss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Wild45 (W₁ W₂)
open TrialPoly
open Uniform.Cubic (On extendI len signDir selectSigns select_abs outside outside_meas orthant orthant_meas)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ g R c₀ h : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {I : Finset (Fin p)}
variable {s θ z y : Vec p} {u : I → Bool} {x : I → ℝ}


open Matrix Gauss
open scoped Matrix

def strip (I : Finset (Fin p)) (y : Vec p) (h : ℝ) :=
  Uniform.Cubic.orthant I (fun i => y i - h) \ Uniform.Cubic.orthant I (fun i => y i + h)

theorem strip_meas (I : Finset (Fin p)) (y : Vec p) (h : ℝ) :
    MeasurableSet (strip I y h) :=
  (Uniform.Cubic.orthant_meas ..).diff (Uniform.Cubic.orthant_meas ..)

theorem strip_law (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (y : Vec p) (h : ℝ) :
    Integrable (gaussEnvelope Y I κ u) ∧
    (∫ x in strip I y h, gaussEnvelope Y I κ u x) ≤
      gaussCost^I.card * (freq n).real {z |
        (∀ i ∈ I, y i - h < selectSigns I u i*(∑ l,z l*trim Y l i)/√(n:ℝ)) ∧
        ¬(∀ i ∈ I, y i + h < selectSigns I u i*(∑ l,z l*trim Y l i)/√(n:ℝ))} := by
  let s := selectSigns I u
  have hs : ∀ i ∈ I, |s i| = 1 := fun i _ => select_abs I u i
  let e := fun x => ∑ i,canonicalTilt Y I s κ x i * extendI I x i
  have he : ∀ x, ∃ θ : Vec p, On θ I ∧ Through Y I s θ (extendI I x) ∧
      e x = ∑ i,θ i*extendI I x i := by
    intro x
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law rg cl io hs x
    exact ⟨_,ht,th,rfl⟩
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
  obtain ⟨R,eq,ru,bd⟩ := square_factor pa sur (cov_diag law.std cl rg.cap hs)
  have en := energy_factor ru eq e he
  refine ⟨weight_integrable ru en,?_⟩
  have m := strip_meas I y h
  change (∫ x in strip I y h,exp (-e x/2)) ≤ _
  rw [transported ru en m,law_mass R A eq m]
  have w : {z | A *ᵥ z ∈ strip I y h} =
      {z : Vec n | (∀ i ∈ I, y i - h < s i*(∑ l,z l*trim Y l i)/√(n:ℝ)) ∧
        ¬(∀ i ∈ I, y i + h < s i*(∑ l,z l*trim Y l i)/√(n:ℝ))} := by
    ext z
    simp only [strip,Set.mem_diff,Uniform.Cubic.orthant,Set.mem_setOf_eq,A,projection,Subtype.forall]
  rw [w,gaussCost,mul_pow,←Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bd (by positivity)) measureReal_nonneg

end HD44.Six.Counts.SparseRank.Tiles
