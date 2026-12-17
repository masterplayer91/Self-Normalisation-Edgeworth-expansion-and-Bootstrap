import SelfNormalized.Section838StripNorm
set_option maxHeartbeats 1800000

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

/-- Characteristic function of a measure on `ℝ`. -/
def chf (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ

theorem chf_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (a t : ℝ) :
    (∫ y, Complex.exp (↑(t * (a * ∑ i, y i)) * Complex.I) ∂Measure.pi (fun _ : Fin m => μ)) =
      chf μ (t * a) ^ m := by
  have e : ∀ y : Fin m → ℝ, Complex.exp (↑(t * (a * ∑ i, y i)) * Complex.I) =
      ∏ i, Complex.exp (↑(t * a * y i) * Complex.I) := by
    intro y
    rw [← Complex.exp_sum]; congr 1
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  let ms : ∀ _ : Fin m, MeasureSpace ℝ := fun _ => ⟨μ⟩
  have := @integral_fintype_prod_eq_prod ℂ _ (Fin m) _ (fun _ => ℝ)
    (fun _ x => Complex.exp (↑(t * a * x) * Complex.I)) ms
    (fun _ => inferInstanceAs (SigmaFinite μ))
  calc _ = ∏ _i : Fin m, ∫ x, Complex.exp (↑(t * a * x) * Complex.I) ∂μ := this
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

theorem chf_norm_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : ‖chf μ t‖ ≤ 1 := by
  unfold chf
  calc ‖∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ‖
      ≤ ∫ x, ‖Complex.exp (↑(t * x) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
    _ = 1 := by
      have : ∀ x : ℝ, ‖Complex.exp (↑(t * x) * Complex.I)‖ = 1 :=
        fun x => Complex.norm_exp_ofReal_mul_I _
      simp only [this, MeasureTheory.integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one]

theorem chf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (chf μ) := by
  refine continuous_of_dominated (bound := fun _ => (1:ℝ)) (fun t => ?_) (fun t => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.cexp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I]
  · exact Continuous.cexp ((Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)).mul continuous_const)

theorem pow_le_exp_of_le {x m : ℝ} {k : ℕ} (hk : (k : ℝ) = m) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 - x / m) (hm : 0 < m) : q ^ k ≤ exp (-x) := by
  have h1 : q ≤ exp (-(x / m)) := hq.trans (by linarith [add_one_le_exp (-(x / m))])
  calc q ^ k ≤ exp (-(x / m)) ^ k := pow_le_pow_left₀ hq0 h1 k
    _ = exp (-x) := by
      rw [← exp_nat_mul, hk]; congr 1; field_simp; ring

theorem chf_map_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (t : ℝ) :
    (∫ x, Complex.exp (↑(t * x) * Complex.I)
      ∂(Measure.pi (fun _ : Fin m => μ)).map (fun y : Fin m → ℝ => (∑ i, y i) / √(m : ℝ))) =
      chf μ (t * (√(m:ℝ))⁻¹) ^ m := by
  have hSm : Measurable (fun y : Fin m → ℝ => (∑ i, y i) / √(m : ℝ)) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hc : Continuous fun x : ℝ => Complex.exp (↑(t * x) * Complex.I) := by fun_prop
  rw [integral_map hSm.aemeasurable hc.aestronglyMeasurable]
  rw [← chf_sum μ (m := m) ((√(m:ℝ))⁻¹) t]
  congr 1; funext y
  rw [div_eq_mul_inv, mul_comm (∑ i, y i)]

theorem chf_normsq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖chf μ t‖ ^ 2 = ∫ z, cos (t * (z.1 - z.2)) ∂μ.prod μ := by
  have hc : ∀ u : ℝ, (starRingEnd ℂ) (Complex.exp (↑u * Complex.I)) =
      Complex.exp (↑(-u) * Complex.I) := by
    intro u; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hconj : (starRingEnd ℂ) (chf μ t) = ∫ y, Complex.exp (↑(-(t * y)) * Complex.I) ∂μ := by
    unfold chf; rw [← integral_conj]; simp_rw [hc]
  have hprod : chf μ t * (starRingEnd ℂ) (chf μ t) =
      ∫ z, Complex.exp (↑(t * (z.1 - z.2)) * Complex.I) ∂μ.prod μ := by
    rw [hconj]; unfold chf
    rw [← integral_prod_mul (μ := μ) (ν := μ) (fun x => Complex.exp (↑(t * x) * Complex.I))
      (fun y => Complex.exp (↑(-(t * y)) * Complex.I))]
    congr 1; funext z; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hn : ‖chf μ t‖ ^ 2 = (chf μ t * (starRingEnd ℂ) (chf μ t)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hn, hprod]
  have hint : Integrable (fun z : ℝ × ℝ => Complex.exp (↑(t * (z.1 - z.2)) * Complex.I)) (μ.prod μ) :=
    Integrable.mono' (integrable_const 1) (by fun_prop : Continuous fun z : ℝ × ℝ =>
      Complex.exp (↑(t * (z.1 - z.2)) * Complex.I)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp only; rw [Complex.exp_ofReal_mul_I_re])

theorem one_sub_cos_two_mul_le (x : ℝ) : 1 - cos (2 * x) ≤ 4 * (1 - cos x) := by
  rw [cos_two_mul]; nlinarith [cos_le_one x, neg_one_le_cos x]

theorem chf_doubling (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - ‖chf μ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖chf μ t‖ ^ 2) := by
  rw [chf_normsq, chf_normsq]
  have hi : ∀ r : ℝ, Integrable (fun z : ℝ × ℝ => cos (r * (z.1 - z.2))) (μ.prod μ) := fun r =>
    Integrable.mono' (integrable_const 1) (by fun_prop : Continuous fun z : ℝ × ℝ =>
      cos (r * (z.1 - z.2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have e1 : 1 - ∫ z, cos (2 * t * (z.1 - z.2)) ∂μ.prod μ =
      ∫ z, (1 - cos (2 * t * (z.1 - z.2))) ∂μ.prod μ := by
    rw [integral_sub (integrable_const 1) (hi _)]; simp
  have e2 : 4 * (1 - ∫ z, cos (t * (z.1 - z.2)) ∂μ.prod μ) =
      ∫ z, 4 * (1 - cos (t * (z.1 - z.2))) ∂μ.prod μ := by
    rw [MeasureTheory.integral_const_mul, integral_sub (integrable_const 1) (hi _)]; simp
  rw [e1, e2]
  refine integral_mono ((integrable_const 1).sub (hi _)) (((integrable_const 1).sub (hi _)).const_mul 4)
    fun z => ?_
  have := one_sub_cos_two_mul_le (t * (z.1 - z.2))
  simp only
  rwa [show 2 * (t * (z.1 - z.2)) = 2 * t * (z.1 - z.2) by ring] at this

theorem chf_doubling_iter (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (k : ℕ) :
    1 - ‖chf μ (2 ^ k * t)‖ ^ 2 ≤ 4 ^ k * (1 - ‖chf μ t‖ ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := chf_doubling μ (2 ^ k * t)
    rw [show 2 * (2 ^ k * t) = 2 ^ (k + 1) * t by ring] at h
    calc 1 - ‖chf μ (2 ^ (k + 1) * t)‖ ^ 2 ≤ 4 * (1 - ‖chf μ (2 ^ k * t)‖ ^ 2) := h
      _ ≤ 4 * (4 ^ k * (1 - ‖chf μ t‖ ^ 2)) := by linarith
      _ = _ := by ring

theorem chf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : chf μ 0 = 1 := by
  simp [chf]

theorem pi_map_coord {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (fm : Measurable f) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => μ)).map (fun x i => f (x i)) =
      Measure.pi (fun _ : Fin m => μ.map f) := by
  have hF : Measurable (fun x : Fin m → α => fun i => f (x i)) :=
    measurable_pi_lambda _ fun i => fm.comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map fm.aemeasurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
  have : (fun x : Fin m → α => fun i => f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => f ⁻¹' s i := by
    ext x; simp
  rw [this, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply fm (hs i)).symm


end Section813
end OrdinaryWildThreeHalves
