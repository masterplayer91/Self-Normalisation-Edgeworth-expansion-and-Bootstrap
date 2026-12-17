import ShortCenterOffset
import MixSplitLabels
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

theorem paired_moment (p D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    ∀ n i m g : ℕ, 0 < n → g ≤ n → ∀ L : ℝ,
    let ν := (rawSample P n).restrict (manyBad L i)ᶜ
    let f := fun x : Rows n p => (1+‖(offset P L i m x).1‖)^D
    let H := fun t : Rows n p × Vec p => (1+‖(offset P L i m t.1+gaussianPart A n g t.2).1‖)^D
    Integrable f ν → Integrable H (ν.prod (stdLaw p)) ∧
    (∫ t, H t ∂ν.prod (stdLaw p)) ≤ C * ∫ x, f x ∂ν := by
  obtain ⟨C,cn,h⟩ := gauss_offset_moment p D
  refine ⟨C,cn,?_⟩
  intro P A std fac n i m g np gn L ν f H fi
  let μ := stdLaw p
  have h₁ (x : Rows n p) := h P A std fac n g np gn (offset P L i m x)
  have hm : Measurable H := by
    have mo := offset_meas P L i m n
    have mp := part_meas A n g
    exact (measurable_const.add ((mo.comp measurable_fst).add (mp.comp measurable_snd)).fst.norm).pow_const _
  have nonneg (t : Rows n p × Vec p) : 0 ≤ H t := by unfold H; positivity
  have mi : Integrable (fun x => ∫ z, H (x,z) ∂μ) ν := by
    apply (fi.const_mul C).mono' (hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).aestronglyMeasurable
    apply ae_of_all; intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun z => nonneg (x,z)))]
    exact (h₁ x).2
  have hi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (h₁ x).1),?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nonneg _)] using mi
  refine ⟨hi,?_⟩
  rw [integral_prod H hi,← integral_const_mul]
  exact integral_mono mi (fi.const_mul C) (fun x => (h₁ x).2)
end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.paired_moment
