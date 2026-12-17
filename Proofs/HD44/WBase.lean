import HD44.WBaseNorm
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}

open Gauss

theorem base_factor (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) :
    ∃ R : Matrix I I ℝ, IsUnit R ∧
      R * Rᵀ = signedMap Y I (selectSigns I u) * (signedMap Y I (selectSigns I u))ᵀ := by
  let A := signedMap Y I (selectSigns I u)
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
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io hs x
    exact ⟨_,cov_through ht th⟩
  obtain ⟨R,eq,ru,_⟩ := square_factor pa sur (cov_diag law.std cl r.cap hs)
  exact ⟨R,ru,eq⟩

theorem base_freq_integrable (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) :
    Integrable (fun v : I → ℝ => exp (-(∑ l, (∑ j : I,
      (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2)) := by
  obtain ⟨R,ru,eq⟩ := base_factor mn kp law r cl io u
  exact (frequency_normalization ru eq).1

/-- The two Gaussian determinants cancel. The resulting density is the
exact distribution of the signed Gaussian projection on the minor. -/
theorem base_set (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    Integrable (baseDensity Y I κ u) ∧
    (∫ x in E,baseDensity Y I κ u x) =
      (freq n).real {z | signedMap Y I (selectSigns I u) *ᵥ z ∈ E} := by
  obtain ⟨R,ru,eq⟩ := base_factor mn kp law r cl io u
  have norm := (frequency_normalization ru eq).2
  let f := canonicalTilt Y I (selectSigns I u) κ
  let e := fun x => ∑ j,f x j * extendI I x j
  have en := energy_factor ru eq e (fun x => by
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x
    exact ⟨f x,ht,th,rfl⟩)
  have gi : Integrable (gaussEnvelope Y I κ u) := weight_integrable ru en
  have tr : (∫ x in E,gaussEnvelope Y I κ u x) =
      |R.det| * (√(2*Real.pi))^Fintype.card I *
        (freq n).real {z | signedMap Y I (selectSigns I u) *ᵥ z ∈ E} := by
    rw [←law_mass R _ eq me]
    exact transported ru en me
  refine ⟨(gi.mul_const _).div_const _,?_⟩
  unfold baseDensity
  rw [integral_div,integral_mul_const,tr,mul_right_comm]
  simp only [signedMap,of_apply,Fintype.card_coe] at norm
  rw [Fintype.card_coe,norm,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem base_density (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (y : Vec p) :
    Integrable (baseDensity Y I κ u) ∧
    (∫ x in Uniform.Cubic.orthant I y, baseDensity Y I κ u x) =
      (freq n).real {z | ∀ i ∈ I, y i < selectSigns I u i * (∑ l,z l*trim Y l i)/√(n:ℝ)} := by
  obtain ⟨i,h⟩ := base_set mn kp law r cl io u (Uniform.Cubic.orthant_meas I y)
  refine ⟨i,h.trans ?_⟩
  apply congrArg (freq n).real
  ext z
  simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,projection]
  exact Subtype.forall

end HD44.Six.Counts.SparseRank.Tiles
