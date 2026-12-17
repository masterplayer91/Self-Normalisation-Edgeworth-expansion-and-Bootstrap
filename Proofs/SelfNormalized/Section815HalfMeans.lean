/-
  Means of half-sample widths under a product row law: centred sums, their absolute values and
  squares, positive row sums, and the `AvgW` half widths.
-/
import SelfNormalized.Section815InnerAtOne
import SelfNormalized.Section815TiltMoments

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {p k : ℕ}

theorem cSum_eq_sum (ψ : Vec p → ℝ) (μ : ℝ) (a : Rows k p) :
    cSum ψ μ a = ∑ i, (fun y => ψ y - μ) (a i) := rfl

/-- Second moment of a centred sum. -/
theorem cSum_sq_mean (Q : ProbabilityMeasure (Vec p)) {ψ : Vec p → ℝ} (ψm : Measurable ψ)
    (ψ1 : Integrable ψ (Q : Measure (Vec p))) (ψ2 : Integrable (fun y => ψ y ^ 2) (Q : Measure (Vec p)))
    (μ : ℝ) :
    ∫ a, cSum ψ μ a ^ 2 ∂(sample Q k) ≤
      k * ∫ y, (ψ y - μ) ^ 2 ∂(Q : Measure (Vec p)) +
        (k * ((∫ y, ψ y ∂(Q : Measure (Vec p))) - μ)) ^ 2 := by
  have f1 : Integrable (fun y => ψ y - μ) (Q : Measure (Vec p)) := ψ1.sub (integrable_const μ)
  have f2 : Integrable (fun y => (ψ y - μ) ^ 2) (Q : Measure (Vec p)) := by
    have : (fun y => (ψ y - μ) ^ 2) = fun y => ψ y ^ 2 - 2 * μ * ψ y + μ ^ 2 := by funext y; ring
    rw [this]
    exact (ψ2.sub (ψ1.const_mul _)).add (integrable_const _)
  have h := sum_sq_mean_sample (k := k) Q (ψm.sub_const μ) f1 f2
  simp only [cSum_eq_sum]
  rw [integral_sub ψ1 (integrable_const μ), integral_const, smul_eq_mul, measureReal_univ_eq_one,
    one_mul] at h
  exact h

theorem cSum_sq_integrable (Q : ProbabilityMeasure (Vec p)) {ψ : Vec p → ℝ} (ψm : Measurable ψ)
    (ψ1 : Integrable ψ (Q : Measure (Vec p))) (ψ2 : Integrable (fun y => ψ y ^ 2) (Q : Measure (Vec p)))
    (μ : ℝ) : Integrable (fun a : Rows k p => cSum ψ μ a ^ 2) (sample Q k) := by
  have f2 : Integrable (fun y => (ψ y - μ) ^ 2) (Q : Measure (Vec p)) := by
    have : (fun y => (ψ y - μ) ^ 2) = fun y => ψ y ^ 2 - 2 * μ * ψ y + μ ^ 2 := by funext y; ring
    rw [this]
    exact (ψ2.sub (ψ1.const_mul _)).add (integrable_const _)
  show Integrable (fun a : Rows k p => (∑ i, (ψ (a i) - μ)) ^ 2) (sample Q k)
  exact sum_sq_integrable_sample (f := fun y => ψ y - μ) Q (ψm.sub_const μ) f2

/-- `(E|X|)² ≤ E X²` under a probability measure. -/
theorem abs_mean_le_sqrt {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : AEStronglyMeasurable X μ) (h2 : Integrable (fun a => X a ^ 2) μ) :
    ∫ a, |X a| ∂μ ≤ sqrt (∫ a, X a ^ 2 ∂μ) := by
  have hXi : Integrable X μ := by
    refine Integrable.mono' (h2.add (integrable_const 1)) hX (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|X a| - 1), sq_abs (X a)]
  have ha := hXi.abs
  set m := ∫ a, |X a| ∂μ
  have hv : 0 ≤ ∫ a, (|X a| - m) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  have e : ∫ a, (|X a| - m) ^ 2 ∂μ = ∫ a, X a ^ 2 ∂μ - m ^ 2 := by
    have : (fun a => (|X a| - m) ^ 2) = fun a => X a ^ 2 - 2 * m * |X a| + m ^ 2 := by
      funext a; rw [sub_sq, sq_abs]; ring
    have i1 : Integrable (fun a => X a ^ 2 - 2 * m * |X a|) μ := h2.sub (ha.const_mul _)
    rw [this, integral_add i1 (integrable_const _), integral_sub h2 (ha.const_mul _),
      integral_const_mul, integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]
    ring
  rw [e] at hv
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Mean of an absolute centred sum. -/
theorem cSum_abs_mean (Q : ProbabilityMeasure (Vec p)) {ψ : Vec p → ℝ} (ψm : Measurable ψ)
    (ψ1 : Integrable ψ (Q : Measure (Vec p))) (ψ2 : Integrable (fun y => ψ y ^ 2) (Q : Measure (Vec p)))
    (μ : ℝ) :
    ∫ a, |cSum ψ μ a| ∂(sample Q k) ≤
      sqrt (k * ∫ y, (ψ y - μ) ^ 2 ∂(Q : Measure (Vec p)) +
        (k * ((∫ y, ψ y ∂(Q : Measure (Vec p))) - μ)) ^ 2) := by
  have hm : Measurable fun a : Rows k p => cSum ψ μ a := by
    unfold cSum; exact Finset.measurable_sum _ fun i _ => (ψm.comp (measurable_pi_apply i)).sub_const _
  exact (abs_mean_le_sqrt (sample Q k) hm.aestronglyMeasurable
    (cSum_sq_integrable Q ψm ψ1 ψ2 μ)).trans (Real.sqrt_le_sqrt (cSum_sq_mean Q ψm ψ1 ψ2 μ))

/-- Mean of a positive row sum. -/
theorem rowSum_mean (Q : ProbabilityMeasure (Vec p)) {ψ : Vec p → ℝ}
    (ψ1 : Integrable ψ (Q : Measure (Vec p))) :
    ∫ a, ∑ i, ψ (a i) ∂(sample Q k) = k * ∫ y, ψ y ∂(Q : Measure (Vec p)) := by
  show ∫ a, ∑ i, ψ (a i) ∂(Measure.pi fun _ : Fin k => (Q : Measure (Vec p))) = _
  rw [integral_finset_sum _ fun i _ => pi_coord_integrableG (fun _ : Fin k => (Q : Measure (Vec p))) i ψ1]
  rw [Finset.sum_congr rfl fun i _ => pi_coord_integralG (fun _ : Fin k => (Q : Measure (Vec p))) i ψ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem rowSum_integrable (Q : ProbabilityMeasure (Vec p)) {ψ : Vec p → ℝ}
    (ψ1 : Integrable ψ (Q : Measure (Vec p))) :
    Integrable (fun a : Rows k p => ∑ i, ψ (a i)) (sample Q k) :=
  integrable_finset_sum _ fun i _ => pi_coord_integrableG (fun _ : Fin k => (Q : Measure (Vec p))) i ψ1

end Section813
end OrdinaryWildThreeHalves
