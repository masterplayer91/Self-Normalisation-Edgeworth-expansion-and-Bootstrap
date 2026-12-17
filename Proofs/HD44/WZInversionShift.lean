import HD44.WZInversionFreq
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}
open Gauss

theorem envelope_shift (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) {R : Matrix I I ℝ} (ru : IsUnit R)
    (eq : R * Rᵀ = signedMap Y I (selectSigns I u) * (signedMap Y I (selectSigns I u))ᵀ)
    (x c : I → ℝ) :
    gaussEnvelope Y I κ u x * exp (∑ j : I,canonicalTilt Y I (selectSigns I u) κ x j * (R *ᵥ c) j)
      * exp (-(∑ i,c i^2)/2) = gaussEnvelope Y I κ u (x - R *ᵥ c) := by
  let θ := canonicalTilt Y I (selectSigns I u) κ
  let e := fun x => ∑ j,θ x j * extendI I x j
  have en := energy_factor ru eq e (fun x => by
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x
    exact ⟨θ x,ht,th,rfl⟩)
  obtain ⟨z,rfl⟩ := mulVec_surjective_iff_isUnit.mpr ru x
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law r cl io
    (fun i _ => select_abs I u i) (R *ᵥ z)
  have sol := cov_through ht th
  rw [←eq,←mulVec_mulVec] at sol
  have hz := mulVec_injective_iff_isUnit.mpr ru sol
  have cross : (∑ j : I, θ (R *ᵥ z) j * (R *ᵥ c) j) = ∑ j, z j * c j := by
    change (fun j : I => θ (R *ᵥ z) j) ⬝ᵥ (R *ᵥ c) = z ⬝ᵥ c
    rw [dotProduct_mulVec,←mulVec_transpose]
    exact congrArg (fun w => w ⬝ᵥ c) hz
  change exp (-e (R *ᵥ z)/2) * exp (∑ j : I,θ (R *ᵥ z) j * (R *ᵥ c) j) *
    exp (-(∑ i,c i^2)/2) = exp (-e (R *ᵥ z - R *ᵥ c)/2)
  rw [cross,←mulVec_sub,en,en,←exp_add,←exp_add]
  have zz : (∑ i,(z-c) i^2) = (∑ i,z i^2) - 2*(∑ i,z i*c i) + ∑ i,c i^2 := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  rw [zz]
  ring_nf

/-- The translated Fourier integral is the real Gaussian density at
the translated point. The covariance factor may be any square root. -/
theorem wave_shift (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (x m : I → ℝ) :
    (∫ v, gaussianWave Y I κ u x v * Complex.exp (Uniform.Cubic.pair
      (∑ j : I,canonicalTilt Y I (selectSigns I u) κ x j * m j) (∑ j : I,v j*m j))) /
        ((2*Real.pi:ℝ):ℂ)^I.card = (baseDensity Y I κ u (x-m) : ℂ) := by
  obtain ⟨R,ru,eq⟩ := base_factor mn kp law r cl io u
  obtain ⟨c,rfl⟩ := mulVec_surjective_iff_isUnit.mpr ru m
  have env := envelope_shift mn kp law r cl io u ru eq x c
  have cf := frequency_cf ru eq c
  simp only [signedMap,Matrix.of_apply] at cf
  let a := ∑ j : I,canonicalTilt Y I (selectSigns I u) κ x j * (R *ᵥ c) j
  let b := fun v : I → ℝ => ∑ j : I,v j*(R *ᵥ c) j
  let f := fun v : I → ℝ => exp (-(∑ l,(∑ j : I,
    (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2)
  have w (v : I → ℝ) : gaussianWave Y I κ u x v * Complex.exp (Uniform.Cubic.pair a (b v)) =
      ((gaussEnvelope Y I κ u x : ℂ) * (exp a : ℂ)) *
        ((f v : ℂ) * Complex.exp ((b v : ℂ)*Complex.I)) := by
    rw [Uniform.Cubic.pair,Complex.exp_add,←Complex.ofReal_exp,gaussianWave,mul_mul_mul_comm]
  change (∫ v, gaussianWave Y I κ u x v * Complex.exp (Uniform.Cubic.pair a (b v))) / _ = _
  simp_rw [w]
  rw [integral_const_mul]
  change (∫ v, (f v : ℂ) * Complex.exp ((b v : ℂ)*Complex.I)) =
    ((∫ v, f v : ℝ):ℂ) * (exp (-(∑ i,c i^2)/2):ℂ) at cf
  rw [cf,baseDensity,←env,Complex.ofReal_div,Complex.ofReal_pow]
  simp only [Complex.ofReal_mul]
  unfold a f
  ring

end HD44.Six.Counts.SparseRank.Tiles
