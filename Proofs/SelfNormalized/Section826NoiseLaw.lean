import SelfNormalized.Section826NoiseScale
import SelfNormalized.Section826NoiseIndex
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal FourierTransform RealInnerProductSpace
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.EmpiricalOrdinary SelfNormalized.OrdinaryCLT
set_option maxHeartbeats 1200000
variable {p n : ℕ}


theorem noiseTail (ι : Type) [Fintype ι] (hn : 0 < n) :
    let r := 8*π/(n:ℝ)^4
    let K := noiseSpatial (Fintype.card ι) r ∘ noiseCoordinates ι
    (∫ y in {y : ι → ℝ | 1/(n:ℝ)^2 ≤ ‖y‖}, K y) ≤
      (8*π*noiseMoment (Fintype.card ι))/(n:ℝ)^2 := by
  intro r K
  let p := Fintype.card ι
  let T := noiseCoordinates ι
  let S := {y : ι → ℝ | 1/(n:ℝ)^2 ≤ ‖y‖}
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp : 0 < r := by dsimp [r]; positivity
  have mp := noiseCoordinates_volume ι
  have ki : Integrable K := (mp.integrable_comp_emb T.measurableEmbedding).mpr (noiseSpatial_int p rp)
  have kn (y) : 0 ≤ K y := noiseSpatial_nonneg p rp _
  let f := fun z : EV p => ‖z‖ * noiseSpatial p r z
  have fi : Integrable (f ∘ T) :=
    (mp.integrable_comp_emb T.measurableEmbedding).mpr (noiseSpatial_moment p rp).1
  have fn (y) : 0 ≤ (f ∘ T) y := mul_nonneg (norm_nonneg _) (kn y)
  have sm : MeasurableSet S := measurableSet_le measurable_const measurable_id.norm
  calc
    (∫ y in S, K y) ≤ ∫ y in S, (n:ℝ)^2 * (f ∘ T) y := by
      apply setIntegral_mono_on ki.integrableOn (fi.const_mul _).integrableOn sm
      intro y hy
      have q : 1 ≤ ‖T y‖ * (n:ℝ)^2 :=
        (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp
          ((show 1/(n:ℝ)^2 ≤ ‖y‖ from hy).trans (noiseCoordinates_norm y))
      change K y ≤ (n:ℝ)^2 * (‖T y‖ * K y)
      exact (le_mul_of_one_le_left (kn y) q).trans_eq (by ring)
    _ ≤ ∫ y, (n:ℝ)^2 * (f ∘ T) y :=
      setIntegral_le_integral (fi.const_mul _) (ae_of_all _ fun y =>
        mul_nonneg (sq_nonneg _) (fn y))
    _ = _ := by
      rw [integral_const_mul, show (∫ y, (f ∘ T) y) = ∫ z, f z from mp.integral_comp' f,
        (noiseSpatial_moment p rp).2]
      dsimp only [r, p]
      field_simp
      ring

/-- A numerator smoothing kernel for any finite coordinate set, with a
single tail constant for every positive sample size. The inversion integral
uses positive phase and unscaled Lebesgue measure. -/
theorem exists_band_noise (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (k : (ι → ℝ) → ℂ) (K : (ι → ℝ) → ℝ),
      Continuous k ∧ Integrable k ∧ (∀ s, ‖k s‖ ≤ 1) ∧
      (∀ s, (n:ℝ)^4 ≤ ‖s‖ → k s = 0) ∧
      Continuous K ∧ Integrable K ∧ (∀ y, 0 ≤ K y) ∧ (∫ y, K y) = 1 ∧
      (∫ y in {y : ι → ℝ | 1/(n:ℝ)^2 ≤ ‖y‖}, K y) ≤ C/(n:ℝ)^2 ∧
      ∀ y : ι → ℝ, (∫ s, k s * Complex.exp (((∑ j, s j*y j : ℝ) : ℂ)*Complex.I)) = (K y : ℂ) := by
  let p := Fintype.card ι
  let T := noiseCoordinates ι
  have mp := noiseCoordinates_volume ι
  have mc := noiseCoordinates_cont ι
  have mn := noiseMoment_nn p
  refine ⟨1+8*π*noiseMoment p, by positivity, ?_⟩
  intro n hn
  let r := 8*π/(n:ℝ)^4
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp : 0 < r := by dsimp [r]; positivity
  refine ⟨noiseFrequency p r ∘ T, noiseSpatial p r ∘ T,
    (noiseFrequency_cont p r).comp mc,
    (mp.integrable_comp_emb T.measurableEmbedding).mpr (noiseFrequency_int p rp),
    fun s => noiseFrequency_bound p r (T s), ?_,
    (noiseSpatial_cont p r).comp mc,
    (mp.integrable_comp_emb T.measurableEmbedding).mpr (noiseSpatial_int p rp),
    fun y => noiseSpatial_nonneg p rp (T y),
    (mp.integral_comp' (noiseSpatial p r)).trans (noiseSpatial_mass p rp), ?_, ?_⟩
  · intro s hs
    apply noiseFrequency_zero p rp (T s)
    calc 8*π = r * (n:ℝ)^4 := (div_mul_cancel₀ _ (pow_ne_zero 4 np.ne')).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans (noiseCoordinates_norm s)) rp.le
  · exact (noiseTail ι hn).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  intro y
  simp only [Function.comp_apply, ← noiseCoordinates_wave]
  exact (mp.integral_comp' (fun s => noiseFrequency p r s * wave s (T y))).trans
    (noiseFrequency_inversion p rp (T y))

#print axioms exists_band_noise
end SelfNormalized.TwoRunBounds
end
