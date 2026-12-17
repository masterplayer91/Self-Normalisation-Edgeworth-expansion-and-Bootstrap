import HD44.LowFrequencyReduction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Uniform.Cubic (Labels lowDensity extendI len prefactor blockTransform)
set_option maxHeartbeats 1500000
variable {n p : ℕ} {ι : Type} [Fintype ι]

theorem extendI_neg (I : Finset (Fin p)) (v : I → ℝ) (i : Fin p) :
    extendI I (-v) i = -extendI I v i := by
  by_cases hi : i ∈ I <;> simp [extendI, hi]

theorem len_neg (I : Finset (Fin p)) (v : I → ℝ) : len I (-v) = len I v := by
  simp only [len,extendI_neg,neg_sq]

theorem conj_exp_pair (x y : ℝ) :
    conj (Complex.exp (Uniform.Cubic.pair x y)) = Complex.exp (Uniform.Cubic.pair x (-y)) := by
  simp [← Complex.exp_conj,Uniform.Cubic.pair]

theorem conj_prefactor (I : Finset (Fin p)) (θ x : Vec p) (σ : ℝ) (v : I → ℝ) :
    conj (prefactor I θ x σ v) = prefactor I θ x σ (-v) := by
  unfold prefactor
  rw [conj_exp_pair,len_neg]
  simp only [extendI_neg,neg_mul,mul_neg,Finset.sum_neg_distrib,neg_neg,neg_add]

theorem conj_inversion (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ x : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) :
    conj (Uniform.Cubic.inversion Y l a s θ x ν I σ v) =
      Uniform.Cubic.inversion Y l a s θ x ν I σ (-v) := by
  unfold Uniform.Cubic.inversion
  rw [map_mul,conj_prefactor]
  unfold blockTransform
  rw [← integral_conj]
  simp only [extendI_neg,neg_mul,Finset.sum_neg_distrib,conj_exp_pair]

/-- Reflection preserves the frequency cutoff and the ambient Lebesgue measure.
This also covers non-integrable inputs under Lean's totalized integral. -/
theorem symmetric_low_integral (n : ℕ) (I : Finset (Fin p)) (c₀ : ℝ) (f : (I → ℝ) → ℂ)
    (hf : ∀ v, conj (f v) = f (-v)) :
    conj (∫ v in (Uniform.Cubic.outside n I c₀)ᶜ, f v) =
      ∫ v in (Uniform.Cubic.outside n I c₀)ᶜ, f v := by
  let S := (Uniform.Cubic.outside n I c₀)ᶜ
  have me (j : Fin p) : Measurable (fun v => extendI I v j) := by
    by_cases h : j ∈ I
    · simp only [extendI,dif_pos h]
      exact measurable_pi_apply _
    · simp only [extendI,dif_neg h]
      exact measurable_const
  have ml : Measurable (len I) := (Finset.measurable_sum _
    (fun j _ => (me j).pow_const 2)).sqrt
  have ms : MeasurableSet S := (measurableSet_le measurable_const ml).compl
  have symm (v : I → ℝ) : -v ∈ S ↔ v ∈ S := by
    simp only [S, Set.mem_compl_iff, Uniform.Cubic.outside, Set.mem_setOf_eq, len_neg]
  rw [← integral_indicator ms, ← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self (S.indicator f) volume)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases h : v ∈ S
  · simp [Set.indicator, h, symm, hf]
  · simp [Set.indicator, h, symm]

theorem low_real (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ x : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ c₀ : ℝ) :
    ((lowDensity Y l a s θ x ν I σ c₀).re : ℂ) = lowDensity Y l a s θ x ν I σ c₀ := by
  apply Complex.conj_eq_iff_re.mp
  unfold lowDensity
  rw [map_div₀,map_pow,Complex.conj_ofReal,symmetric_low_integral n I c₀ _
    (conj_inversion Y l a s θ x ν I σ)]

end HD44.Six.Counts.SparseRank.Tiles
