import MixSplitCore
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {d : ℝ → ℝ} {B : Set (Vec p)}

theorem data_meas (n : ℕ) : Measurable (dataStep (p:=p) n) := by
  have cm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro k
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply k)
  exact (measurable_const.smul cm).prodMk (measurable_const.smul
    (measurable_pi_lambda _ (fun j => ((measurable_pi_apply j).comp cm).pow_const (2:ℕ))))

theorem gauss_meas (n : ℕ) : Measurable (gaussStep (p:=p) n) := by
  exact (measurable_const.smul measurable_id).prodMk measurable_const

theorem sample_meas (n k : ℕ) : Measurable (samplePart (p:=p) (n:=n) k) := by
  apply Finset.measurable_sum; intro j _
  by_cases h : j.val < k
  · simp only [h,if_true]
    exact (data_meas n).comp (measurable_pi_apply j)
  simp only [h,if_false,not_false_eq_true]
  exact measurable_const

theorem part_meas (A : Matrix (Fin p) (Fin p) ℝ) (n m : ℕ) :
    Measurable (gaussianPart A n m) :=
  (measurable_const.smul (measurable_const.smul (mat_meas A))).prodMk measurable_const

theorem accept_meas (md : Measurable d) (mb : MeasurableSet B) : Measurable (accept d B) := by
  refine (measurable_const.indicator mb).comp ?_
  apply measurable_pi_lambda; intro j
  exact ((measurable_pi_apply j).comp measurable_fst).div
    (md.comp ((measurable_pi_apply j).comp measurable_snd))

theorem accept_bound (d : ℝ → ℝ) (B : Set (Vec p)) (u : State p) : |accept d B u| ≤ 1 := by
  unfold accept Set.indicator
  split <;> simp

theorem residual_meas (md : Measurable d) (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (n i k m : ℕ) :
    Measurable (residual d L P A B n i k m) := by
  let μ := (rawSample P n).restrict (manyBad L i)ᶜ
  let f := fun y : (State p × Rows n p) × Vec p =>
    accept d B (y.1.1 + samplePart k y.1.2 + gaussianPart A n m y.2)
  have mf : Measurable f := (accept_meas md mb).comp
    (((measurable_fst.comp measurable_fst).add
    ((sample_meas n k).comp (measurable_snd.comp measurable_fst))).add
    ((part_meas A n m).comp measurable_snd))
  exact ((mf.stronglyMeasurable.integral_prod_right' (ν:=stdLaw p)).integral_prod_right' (ν:=μ)).measurable

theorem residual_bound (d : ℝ → ℝ) (B : Set (Vec p))
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (n i k m : ℕ) (u : State p) :
    |residual d L P A B n i k m u| ≤ 1 := by
  let μ := (rawSample P n).restrict (manyBad L i)ᶜ
  have sub : μ.real Set.univ ≤ 1 := by
    unfold μ
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact measureReal_le_one
  unfold residual
  refine abs_integral_le_integral_abs.trans ?_
  apply le_trans (b:=∫ _ : Rows n p, (1:ℝ) ∂μ)
  · apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
    refine ae_of_all _ fun x => abs_integral_le_integral_abs.trans ?_
    apply le_trans (b:=∫ _ : Vec p, (1:ℝ) ∂stdLaw p)
    · exact integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
        (ae_of_all _ fun _ => accept_bound _ _ _)
    simp
  simpa using sub

end SelfNormalized.FixedEndpoint.Mixed
