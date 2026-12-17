import MixSplitGaussian
import MixSplitData
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {d : ℝ → ℝ} {B : Set (Vec p)} {n k i : ℕ}

theorem residual_data (md : Measurable d) (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (ki : i ≤ k) (kn : k < n) (m : ℕ) (u : State p) :
    residual d L P A B n i (k+1) m u =
      ∫ y, residual d L P A B n i k m (u + dataStep n y) ∂(P : Measure (Vec p)) := by
  let F := fun v : State p => ∫ z, accept d B (u + v + gaussianPart A n m z) ∂stdLaw p
  have mf : Measurable F := by
    have h : Measurable (fun z : State p × Vec p =>
        accept d B (u + z.1 + gaussianPart A n m z.2)) :=
      (accept_meas md mb).comp ((measurable_const.add measurable_fst).add
         ((part_meas A n m).comp measurable_snd))
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=stdLaw p)).measurable
  have fb (v : State p) : |F v| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    apply le_trans (b:=∫ _ : Vec p, (1:ℝ) ∂stdLaw p)
    · exact integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
        (ae_of_all _ fun _ => accept_bound _ _ _)
    simp
  have h := sample_shift P L ki kn F mf fb
  simpa only [residual,F,add_assoc] using h

theorem residual_gauss (md : Measurable d) (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (n i k m : ℕ) (u : State p) :
    residual d L P A B n i k (m+1) u =
      ∫ y, residual d L P A B n i k m (u + gaussStep n y)
        ∂(gaussLaw A : Measure (Vec p)) := by
  let μ := (rawSample P n).restrict (manyBad L i)ᶜ
  let ν := (gaussLaw A : Measure (Vec p))
  let G := fun (x : Rows n p) (y : Vec p) =>
    ∫ z, accept d B (u + gaussStep n y + samplePart k x + gaussianPart A n m z) ∂stdLaw p
  have hg : Integrable (Function.uncurry G) (μ.prod ν) := by
    let J := fun z : (Rows n p × Vec p) × Vec p => accept d B
      (u + gaussStep n z.1.2 + samplePart k z.1.1 + gaussianPart A n m z.2)
    have mj : Measurable J := (accept_meas md mb).comp
      (((measurable_const.add ((gauss_meas n).comp (measurable_snd.comp measurable_fst))).add
      ((sample_meas n k).comp (measurable_fst.comp measurable_fst))).add
      ((part_meas A n m).comp measurable_snd))
    have mg : Measurable (Function.uncurry G) :=
      (mj.stronglyMeasurable.integral_prod_right' (ν:=stdLaw p)).measurable
    apply (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs]
    apply abs_integral_le_integral_abs.trans
    apply le_trans (b:=∫ _ : Vec p, (1:ℝ) ∂stdLaw p)
    · exact integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
        (ae_of_all _ fun _ => accept_bound _ _ _)
    simp
  refine Eq.trans ?_ (integral_integral_swap hg)
  apply integral_congr_ae; apply ae_of_all; intro x
  let F := fun v : State p => accept d B (u + samplePart k x + v)
  have mf : Measurable F := (accept_meas md mb).comp (measurable_const.add measurable_id)
  have he := gaussian_shift A n m F mf (fun _ => accept_bound _ _ _)
  refine he.trans ?_
  apply integral_congr_ae; apply ae_of_all; intro y
  apply integral_congr_ae; apply ae_of_all; intro z
  dsimp only [G,F]
  congr 1
  abel

theorem residual_step (md : Measurable d) (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (ki : i ≤ k) (kn : k < n) (m : ℕ) (u : State p) :
    residual d L P A B n i (k+1) m u - residual d L P A B n i k (m+1) u =
      delta P (gaussLaw A) n (residual d L P A B n i k m) u := by
  rw [residual_data md mb L P A ki kn,residual_gauss md mb]
  rfl

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.residual_step
