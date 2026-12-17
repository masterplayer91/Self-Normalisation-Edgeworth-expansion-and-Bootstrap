/-
  §8.12, Gaussian integration by parts (Stein's identity) `E[ξ g(ξ)] = E[g'(ξ)]` for a bounded
  `C¹` function with bounded derivative: the basic step of the p-dimensional Gaussian interpolation
  (heat equation) for the dimension-free covariance expansion.
-/
import SelfNormalized.Section812Moved

open Real MeasureTheory ProbabilityTheory Set

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gd0_eq_pdf : gd0 = gaussianPDFReal 0 1 := funext fun x => by
  simp [gd0, gaussianPDFReal]

theorem gd0_integrable : Integrable gd0 := by
  rw [gd0_eq_pdf]; exact integrable_gaussianPDFReal 0 1

theorem gd1_integrable : Integrable gd1 := by
  have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (-(√(2 * π))⁻¹)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [gd1, gd0]
  ring_nf

theorem gauss_integral_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal 0 1) = ∫ x, gd0 x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gd0_eq_pdf]
  rfl

/-- **Stein's identity.** -/
theorem stein {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {C : ℝ}
    (hgb : ∀ x, |g x| ≤ C) (hg'b : ∀ x, |g' x| ≤ C) (hg'm : Measurable g') :
    ∫ x, x * g x ∂(gaussianReal 0 1) = ∫ x, g' x ∂(gaussianReal 0 1) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  rw [gauss_integral_eq, gauss_integral_eq]
  have h1 : Integrable (g * gd1) :=
    gd1_integrable.bdd_mul hgc.aestronglyMeasurable ⟨C, fun x => by rw [Real.norm_eq_abs]; exact hgb x⟩
  have h2 : Integrable (g' * gd0) :=
    gd0_integrable.bdd_mul hg'm.aestronglyMeasurable ⟨C, fun x => by rw [Real.norm_eq_abs]; exact hg'b x⟩
  have h3 : Integrable (g * gd0) :=
    gd0_integrable.bdd_mul hgc.aestronglyMeasurable ⟨C, fun x => by rw [Real.norm_eq_abs]; exact hgb x⟩
  have := integral_mul_deriv_eq_deriv_mul_of_integrable hg gd0_hasDeriv h1 h2 h3
  have e1 : ∫ x, gd0 x * (x * g x) = -∫ x, g x * gd1 x := by
    rw [← integral_neg]; congr 1; funext x; simp only [gd1]; ring
  have e2 : ∫ x, gd0 x * g' x = ∫ x, g' x * gd0 x := by congr 1; funext x; ring
  rw [e1, e2, this, neg_neg]

/-- **Coordinate Stein identity under the standard Gaussian vector.** -/
theorem stein_coord {m : ℕ} (a : Fin (m + 1)) {G G' : (Fin (m + 1) → ℝ) → ℝ}
    (hG : ∀ ξ, HasDerivAt (fun t => G (Function.update ξ a t)) (G' ξ) (ξ a)) {C : ℝ}
    (hGb : ∀ ξ, |G ξ| ≤ C) (hG'b : ∀ ξ, |G' ξ| ≤ C) (hGc : Continuous G) (hG'm : Measurable G') :
    ∫ ξ, ξ a * G ξ ∂(stdPi (Fin (m + 1))) = ∫ ξ, G' ξ ∂(stdPi (Fin (m + 1))) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) a
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) a
  set ν := Measure.pi fun _ : Fin m => gaussianReal 0 1
  have hsymm : ∀ F : (Fin (m + 1) → ℝ) → ℝ, ∫ ξ, F ξ ∂(stdPi (Fin (m + 1))) =
      ∫ q, F (e.symm q) ∂((gaussianReal 0 1).prod ν) := fun F => by
    rw [← hmp.integral_comp' (g := fun q => F (e.symm q))]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg F (e.symm_apply_apply x).symm)
  have hins : ∀ (t : ℝ) (r : Fin m → ℝ), e.symm (t, r) = Fin.insertNth a t r := fun t r => rfl
  rw [hsymm, hsymm]
  haveI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  have hem : Measurable fun q : ℝ × (Fin m → ℝ) => e.symm q := e.symm.measurable
  have hGm : Measurable G := hGc.measurable
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using gauss_pow_integrable 1
  have hq : Integrable (fun q : ℝ × (Fin m → ℝ) => C * |q.1|) ((gaussianReal 0 1).prod ν) :=
    ((hid.norm.const_mul C).mul_prod (integrable_const (1 : ℝ) (μ := ν))).congr
      (ae_of_all _ fun q => by simp [Real.norm_eq_abs])
  -- the product-side integrands
  have hval : ∀ q : ℝ × (Fin m → ℝ), (e.symm q) a = q.1 := fun q => by
    have := hins q.1 q.2
    rw [show ((q.1, q.2) : ℝ × (Fin m → ℝ)) = q from rfl] at this
    rw [this]; exact Fin.insertNth_apply_same _ _ _
  have hint1 : Integrable (fun q : ℝ × (Fin m → ℝ) => (e.symm q) a * G (e.symm q))
      ((gaussianReal 0 1).prod ν) := by
    have hm1 : Measurable (fun q : ℝ × (Fin m → ℝ) => (e.symm q) a * G (e.symm q)) :=
      ((measurable_pi_apply a).comp hem).mul (hGm.comp hem)
    refine Integrable.mono' hq hm1.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    · rw [Real.norm_eq_abs, hval, abs_mul]
      calc |q.1| * |G (e.symm q)| ≤ |q.1| * C := mul_le_mul_of_nonneg_left (hGb _) (abs_nonneg _)
        _ = C * |q.1| := mul_comm _ _
  have hint2 : Integrable (fun q : ℝ × (Fin m → ℝ) => G' (e.symm q)) ((gaussianReal 0 1).prod ν) :=
    Integrable.mono' (integrable_const C) (hG'm.comp hem).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hG'b _)
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [hins, Fin.insertNth_apply_same]
  have hmeas : Measurable fun t : ℝ => (Fin.insertNth (α := fun _ => ℝ) a t r : Fin (m + 1) → ℝ) := by
    have := hem.comp (measurable_id.prodMk (measurable_const (a := r)))
    simpa [Function.comp_def, hins] using this
  refine stein (g := fun t => G (Fin.insertNth a t r)) (g' := fun t => G' (Fin.insertNth a t r))
    (fun t => ?_) (fun t => hGb _) (fun t => hG'b _) (hG'm.comp hmeas)
  have := hG (Fin.insertNth a t r)
  simp only [Fin.update_insertNth, Fin.insertNth_apply_same] at this
  exact this

end Section811
end OrdinaryWildThreeHalves
