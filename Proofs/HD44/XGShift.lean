import HD44.XGBase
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

open Tiles.Gauss (frequency_cf)
theorem envelope_shift (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) {R : Matrix I I ℝ} (ru : IsUnit R)
    (eq : R * Rᵀ = signedMap F I (selectSigns I u) * (signedMap F I (selectSigns I u))ᵀ)
    (x c : I → ℝ) :
    gaussEnvelope P I κ u x * exp (∑ j : I,canonicalTilt P I (selectSigns I u) κ x j * (R *ᵥ c) j)
      * exp (-(∑ i,c i^2)/2) = gaussEnvelope P I κ u (x - R *ᵥ c) := by
  let θ := canonicalTilt P I (selectSigns I u) κ
  let e := fun x => ∑ j,θ x j * extendI I x j
  have en := energy_factor fac ru eq e (fun x => by
    obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I (fun i _ => select_abs I u i) x
    exact ⟨θ x,ht,th,rfl⟩)
  obtain ⟨z,rfl⟩ := mulVec_surjective_iff_isUnit.mpr ru x
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I
    (fun i _ => select_abs I u i) (R *ᵥ z)
  have sol := cov_through fac ht th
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
theorem wave_shift (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) (x m : I → ℝ) :
    (∫ v, gaussianWave P I κ u x v * Complex.exp (Uniform.Cubic.pair
      (∑ j : I,canonicalTilt P I (selectSigns I u) κ x j * m j) (∑ j : I,v j*m j))) /
        ((2*Real.pi:ℝ):ℂ)^I.card = (baseDensity P I κ u (x-m) : ℂ) := by
  obtain ⟨R,ru,eq,_⟩ := base_factor kp law fac u
  obtain ⟨c,rfl⟩ := mulVec_surjective_iff_isUnit.mpr ru m
  have env := envelope_shift kp law fac u ru eq x c
  have cf := frequency_cf ru eq c
  simp_rw [←freq_quad fac] at cf
  let a := ∑ j : I,canonicalTilt P I (selectSigns I u) κ x j * (R *ᵥ c) j
  let b := fun v : I → ℝ => ∑ j : I,v j*(R *ᵥ c) j
  let f := fun v : I → ℝ => exp (-quadratic P (signDir (selectSigns I u) (extendI I v))/2)
  have w (v : I → ℝ) : gaussianWave P I κ u x v * Complex.exp (Uniform.Cubic.pair a (b v)) =
      ((gaussEnvelope P I κ u x : ℂ) * (exp a : ℂ)) *
        ((f v : ℂ) * Complex.exp ((b v : ℂ)*Complex.I)) := by
    rw [Uniform.Cubic.pair,Complex.exp_add,←Complex.ofReal_exp,gaussianWave,mul_mul_mul_comm]
  change (∫ v, gaussianWave P I κ u x v * Complex.exp (Uniform.Cubic.pair a (b v))) / _ = _
  simp_rw [w]
  rw [integral_const_mul]
  change (∫ v, (f v : ℂ) * Complex.exp ((b v : ℂ)*Complex.I)) =
    ((∫ v, f v : ℝ):ℂ) * (exp (-(∑ i,c i^2)/2):ℂ) at cf
  rw [cf,baseDensity,←env,Complex.ofReal_div,Complex.ofReal_pow]
  simp only [Complex.ofReal_mul]
  unfold a f
  ring

theorem base_shift (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) (m : I → ℝ) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    Integrable (fun x => baseDensity P I κ u (x-m)) ∧
    (∫ x in E, baseDensity P I κ u (x-m)) =
      (freq p).real {z | signedMap F I (selectSigns I u) *ᵥ z + m ∈ E} := by
  have ma : MeasurableSet {x | x + m ∈ E} := me.preimage (measurable_id.add_const m)
  obtain ⟨hi,h⟩ := base_set kp law fac u ma
  refine ⟨?_,Eq.trans ?_ h⟩
  · simp only [sub_eq_add_neg]
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (measurePreserving_add_right volume (-m)))
  rw [←integral_indicator me,←integral_indicator ma,
    ←integral_add_right_eq_self (E.indicator (fun x => baseDensity P I κ u (x-m))) m]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases hx : x+m ∈ E <;> simp [hx]

theorem wave_shift_set (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) (m : I → ℝ) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    (∫ x in E, ((∫ v, gaussianWave P I κ u x v * Complex.exp (Uniform.Cubic.pair
      (∑ j : I,canonicalTilt P I (selectSigns I u) κ x j * m j) (∑ j : I,v j*m j))) /
        ((2*Real.pi:ℝ):ℂ)^I.card).re) =
      (freq p).real {z | signedMap F I (selectSigns I u) *ᵥ z + m ∈ E} := by
  simp_rw [wave_shift kp law fac u,Complex.ofReal_re]
  exact (base_shift kp law fac u m me).2

theorem wave_shift_orthant (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (u : I → Bool) (m : I → ℝ) (y : Vec p) :
    (∫ x in Uniform.Cubic.orthant I y, ((∫ v, gaussianWave P I κ u x v *
      Complex.exp (Uniform.Cubic.pair (∑ j : I,canonicalTilt P I (selectSigns I u) κ x j * m j)
        (∑ j : I,v j*m j))) / ((2*Real.pi:ℝ):ℂ)^I.card).re) =
      (freq p).real {z | ∀ j : I, y j < selectSigns I u j *
        (∑ i,z i*rowsOf F i j) + m j} := by
  rw [wave_shift_set kp law fac u m (Uniform.Cubic.orthant_meas I y)]
  simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,Pi.add_apply,projection]


end HD44.Six.Counts.SparseRank.Pop
