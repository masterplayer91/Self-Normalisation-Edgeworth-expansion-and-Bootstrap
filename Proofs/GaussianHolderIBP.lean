import GaussianHolderScalar

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open MeasureTheory ProbabilityTheory ScalarEdgeworth Specification PopulationAssembly Real Filter
open scoped BigOperators

private theorem gaussian_score_integrable : Integrable (fun x => -x*density x) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul (-(Real.sqrt (2*Real.pi))⁻¹)
  convert h using 1
  funext x
  rw [density_closed]
  ring_nf

/-- Scalar Gaussian integration by parts at a bounded differentiable test with
bounded measurable derivative, obtained from Lebesgue integration by parts. -/
theorem scalar_stein (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x)
    (m : Measurable f') (b : ∃ C, ∀ x, ‖f x‖ ≤ C) (b' : ∃ C, ∀ x, ‖f' x‖ ≤ C) :
    (∫ x, f' x ∂gaussianReal 0 1) = ∫ x, x*f x ∂gaussianReal 0 1 := by
  have df : Differentiable ℝ f := fun x => (h x).differentiableAt
  have fden : Integrable (fun x => density x*f x) := by
    simpa [mul_comm] using (integrable_gaussianPDFReal 0 1).bdd_mul df.continuous.aestronglyMeasurable b
  have dden : Integrable (fun x => density x*f' x) := by
    simpa [mul_comm] using (integrable_gaussianPDFReal 0 1).bdd_mul m.aestronglyMeasurable b'
  have sden : Integrable (fun x => (-x*density x)*f x) := by
    simpa [mul_comm] using gaussian_score_integrable.bdd_mul df.continuous.aestronglyMeasurable b
  have ib := integral_mul_deriv_eq_deriv_mul_of_integrable density_derivative h dden sden fden
  simp_rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0), smul_eq_mul]
  change (∫x, density x*f' x) = ∫x, density x*(x*f x)
  rw [ib,←integral_neg]
  exact integral_congr_ae (Eventually.of_forall (fun x => by ring))

/-- Integration by parts for a single latent coordinate of the actual product
standard Gaussian. All remaining coordinates are held fixed inside the scalar
identity. -/
theorem coordinate_stein {p : ℕ} (j : Fin (p+1)) (F Fx : Vec (p+1) → ℝ)
    (hF : Measurable F) (hFx : Measurable Fx)
    (bound : ∃ C, ∀ x, ‖F x‖≤C) (bound' : ∃ C, ∀ x, ‖Fx x‖≤C)
    (spatial : ∀ (rest : Vec p) x, HasDerivAt (fun y => F (j.insertNth y rest)) (Fx (j.insertNth x rest)) x) :
    (∫ g, Fx g ∂standardArray (p+1)) = ∫ g, g j*F g ∂standardArray (p+1) := by
  classical
  let ν := gaussianReal 0 1
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) j
  have hpres := (measurePreserving_piFinSuccAbove (fun _ : Fin (p+1) => ν) j).symm
  have one : Integrable (fun x : ℝ => x) ν := by
    have h2 := PositiveScalar.normal_moment_24.1
    have sq : Integrable (fun x : ℝ => x^2) ν := by
      by_contra hn
      have := integral_undef hn
      change (∫ x:ℝ,x^2 ∂ν)=1 at h2
      linarith
    have hp := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sq
    exact hp.integrable (by norm_num)
  have mf : ∀ r : Vec p, Measurable (fun x => Fx (j.insertNth x r)) := by
    intro r; exact hFx.comp ((e.symm.measurable).comp (measurable_id.prodMk measurable_const))
  change (∫ g, Fx g ∂Measure.pi (fun _ : Fin (p+1) => ν)) = ∫ g, g j*F g ∂Measure.pi (fun _ : Fin (p+1) => ν)
  rw [←hpres.integral_comp' Fx,←hpres.integral_comp' (fun g => g j*F g)]
  have md : Integrable (fun z : ℝ × Vec p => Fx (e.symm z)) (ν.prod (standardArray p)) := by
    exact (integrable_const bound'.choose).mono' (hFx.comp e.symm.measurable).aestronglyMeasurable (Eventually.of_forall (fun _ => bound'.choose_spec _))
  have mcoord : Integrable (fun z : ℝ × Vec p => z.1) (ν.prod (standardArray p)) := by
    simpa using one.mul_prod (integrable_const (μ:=standardArray p) (1:ℝ))
  have mm : Integrable (fun z : ℝ × Vec p => ((e.symm z) j)*F (e.symm z)) (ν.prod (standardArray p)) := by
    have h := mcoord.bdd_mul (hF.comp e.symm.measurable).aestronglyMeasurable
       (f:=fun z : ℝ×Vec p => F (e.symm z)) ⟨bound.choose,fun _ => bound.choose_spec _⟩
    simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,mul_comm] using h
  change (∫ z : ℝ × Vec p, Fx (e.symm z) ∂ν.prod (standardArray p)) = ∫ z : ℝ × Vec p, (e.symm z) j*F (e.symm z) ∂ν.prod (standardArray p)
  rw [integral_prod_symm _ md,integral_prod_symm _ mm]
  apply integral_congr_ae; apply Eventually.of_forall; intro r
  have h := scalar_stein (fun y => F (j.insertNth y r)) (fun x => Fx (j.insertNth x r))
      (spatial r) (mf r) ⟨bound.choose,fun _ => bound.choose_spec _⟩ ⟨bound'.choose,fun _ => bound'.choose_spec _⟩
  simpa [e,ν,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv] using h

end SelfNormalized.GaussianHolderHeat
