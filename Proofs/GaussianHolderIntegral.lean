import GaussianHolderIBP

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open MeasureTheory ProbabilityTheory Specification PopulationAssembly Real Filter Finset
open scoped BigOperators Topology

private theorem boundInt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (bound : ∃ C, ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const bound.choose).mono' hf.aestronglyMeasurable (Eventually.of_forall bound.choose_spec)

/-- Integrate the heat supersolution along Gaussian interpolation in n=p+1
latent coordinates. The assumed pointwise chain derivatives and local domination
are explicit analytic regularity hypotheses. Differentiation under the integral,
all coordinate Gaussian integrations by parts, and the resulting inequality
are proved here. No expectation monotonicity or product inequality is assumed. -/
theorem interpolation_derivative_nonneg {p : ℕ} (F F' : ℝ → Vec (p+1) → ℝ)
    (L : Vec (p+1) → ℝ) (B C : Fin (p+1) → Vec (p+1) → ℝ) {σ t ε : ℝ}
    (hσ : 0<σ) (hε : 0<ε) (bound : Vec (p+1) → ℝ)
    (hF : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (standardArray (p+1)))
    (intF : Integrable (F t) (standardArray (p+1))) (mF' : Measurable (F' t))
    (MB : ∀ g τ, τ ∈ Metric.ball t ε → ‖F' τ g‖ ≤ bound g)
    (MI : Integrable bound (standardArray (p+1)))
    (chain : ∀ g τ, τ ∈ Metric.ball t ε → HasDerivAt (fun θ => F θ g) (F' τ g) τ)
    (decompose : ∀ g, F' t g = L g - (1/(2*σ))*(∑ j,g j*B j g))
    (parabolic : ∀ g, 0 ≤ 2*L g - ∑ j, C j g)
    (grad : ∀ j (rest : Vec p) x, HasDerivAt (fun y => B j (j.insertNth y rest)) (σ*C j (j.insertNth x rest)) x)
    (mL : Measurable L) (bdL : ∃ M, ∀ g, ‖L g‖ ≤ M)
    (mB : ∀ j, Measurable (B j)) (bB : ∀ j, ∃ M, ∀ g, ‖B j g‖ ≤ M)
    (mC : ∀ j, Measurable (C j)) (bC : ∀ j, ∃ M, ∀ g, ‖C j g‖ ≤ M) :
    0 ≤ deriv (fun τ => ∫g,F τ g ∂standardArray (p+1)) t := by
  let μ := standardArray (p+1)
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) hε hF intF mF'.aestronglyMeasurable
       (Eventually.of_forall (fun g τ ht => MB g τ ht)) MI (Eventually.of_forall (fun g τ ht => chain g τ ht))
  have si (j : Fin (p+1)) : (∫g,g j*B j g ∂μ)=σ* ∫g,C j g ∂μ := by
    have h := coordinate_stein j (B j) (fun g => σ*C j g) (mB j) (measurable_const.mul (mC j)) (bB j)
       ⟨‖σ‖*(bC j).choose,fun g => by rw [norm_mul];exact mul_le_mul_of_nonneg_left ((bC j).choose_spec _) (norm_nonneg _)⟩ (grad j)
    rw [integral_const_mul] at h
    exact h.symm
  have rid : Integrable id (gaussianReal 0 1) := by
    have sq : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
      by_contra hn
      have eid := integral_undef hn
      linarith [PositiveScalar.normal_moment_24.1]
    exact ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sq).integrable (by norm_num)
  have gi (j : Fin (p+1)) : Integrable (fun g => g j*B j g) μ := by
    have gI : Integrable (fun g : Vec (p+1) => g j) μ :=
       ((PositiveScalar.eval_preserve (gaussianReal 0 1) j).integrable_comp measurable_id.aestronglyMeasurable).2 rid
    simpa only [mul_comm] using gI.bdd_mul (mB j).aestronglyMeasurable (bB j)
  have ci (j : Fin (p+1)) := boundInt μ (C j) (mC j) (bC j)
  have li := boundInt μ L mL bdL
  have normal : 0 ≤ ∫ g, 2*L g-∑j,C j g ∂μ := integral_nonneg parabolic
  rw [integral_sub (li.const_mul 2) (integrable_finset_sum (s:=univ) (fun j _ => ci j)),integral_const_mul,
      integral_finset_sum _ (fun j _ => ci j)] at normal
  rw [hdiff.2.deriv]
  simp_rw [decompose]
  rw [integral_sub li ((integrable_finset_sum (s:=univ) (fun j _ => gi j)).const_mul _),integral_const_mul,
       integral_finset_sum _ (fun j _ => gi j)]
  simp_rw [si]; rw [←mul_sum]
  have c : 1/(2*σ)*σ = 1/2 := by field_simp; ring
  rw [←mul_assoc,c];linarith

end SelfNormalized.GaussianHolderHeat
