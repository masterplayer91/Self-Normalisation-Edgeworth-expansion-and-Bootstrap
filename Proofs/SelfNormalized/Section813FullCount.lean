/-
  The exceedance-count generating function of the lifted Gaussian vector (`rowVec a b`, e.g. the
  full lifted vector `fullV`), through its standard-Gaussian representation `A' g`
  (`subObs_law`) and the unit-variance rescaling `A'' = diag(σ)⁻¹ A'` (`rowVec_count_mgf`):
  `E (1+z)^{#{j ∈ S : s ≤ Vⱼ}} ≤ exp(((1+z)^{K/σ₀²} − 1) log(1/η))` whenever
  `P(∀ j, (A' g)ⱼ ≤ s − δ) ≥ η` for some `δ > 0`.
-/
import SelfNormalized.Section813BonfTail

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)

variable {n p : ℕ}

theorem exCount_id {X : Type*} (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) :
    exCount V s S x = exCount (fun v : Fin p → ℝ => v) s S (V x) := rfl

/-- **Count generating function of a lifted Gaussian vector.** -/
theorem rowVec_count_mgf (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (a b : Fin n → Fin (p + 1) → ℝ)
    (hcov : ∀ r : Fin (p + 1) → ℝ, ∑ m, (∑ l, r l * A' (id l) m) ^ 2 =
      ∑ i, ((∑ j, r j * a i j) ^ 2 + (∑ j, r j * b i j) ^ 2))
    {Kq σ0 z η s δ : ℝ} (hσ0 : 0 < σ0) (hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A' j m ^ 2)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (hK : 0 < Kq) (zp : 0 ≤ z) (ep : 0 < η) (hδ : 0 < δ) (S : Finset (Fin (p + 1)))
    (central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A' id g j ≤ s - δ}) :
    ∫ x, (1 + z) ^ exCount (rowVec a b) s S x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) := by
  classical
  set F : (Fin (p + 1) → ℝ) → ℝ := fun v => (1 + z) ^ exCount (fun v : Fin (p + 1) → ℝ => v) s S v
  have hF : Measurable F := pow_count_measurable measurable_id s S _
  -- law transfer
  have hlaw := subObs_law A' id a b hcov
  have e1 : ∫ x, (1 + z) ^ exCount (rowVec a b) s S x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ g, F (subObs A' id g) ∂(stdPi (Fin (p + 1))) := by
    have h1 : ∫ x, (1 + z) ^ exCount (rowVec a b) s S x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
        ∫ x, F (rowVec a b x)
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl
    rw [h1, ← integral_map (rowVec_measurable a b).aemeasurable hF.aestronglyMeasurable, ← hlaw,
      integral_map (subObs_measurable A' id).aemeasurable hF.aestronglyMeasurable]
  rw [e1]
  -- rescaling
  set σ : Fin (p + 1) → ℝ := fun j => Real.sqrt (∑ m, A' j m ^ 2)
  have hσp : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) (hdiag j))
  have hσsq : ∀ j, σ j ^ 2 = ∑ m, A' j m ^ 2 := fun j => Real.sq_sqrt (by positivity)
  have hσ0j : ∀ j, σ0 ^ 2 ≤ σ j ^ 2 := fun j => (hσsq j).symm ▸ hdiag j
  set A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun j m => A' j m / σ j
  set thr : Fin (p + 1) → ℝ := fun j => (s - δ) / σ j
  have hobs : ∀ g j, correlatedObservation A'' g j = subObs A' id g j / σ j := fun g j => by
    simp only [correlatedObservation, subObs, A'', id, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hunit : ∀ j, ∑ l, A'' j l ^ 2 = 1 := fun j => by
    simp only [A'', div_pow]
    rw [← Finset.sum_div, ← hσsq j, div_self (pow_pos (hσp j) 2).ne']
  have hspec'' : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤
      Kq / σ0 ^ 2 * ∑ j, u j ^ 2 := fun u => by
    have e : ∀ l, ∑ j, u j * A'' j l = ∑ j, (u j / σ j) * A' j l := fun l =>
      Finset.sum_congr rfl fun j _ => by simp only [A'']; ring
    simp_rw [e]
    refine (hspec (fun j => u j / σ j)).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hσ0 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hσp j) 2)]
    exact mul_le_mul_of_nonneg_left (hσ0j j) (sq_nonneg _)
  have hcent : η ≤ (standardArray (p + 1)).real
      {g | ∀ j, correlatedObservation A'' g j ≤ thr j} := by
    have : {g : Fin (p + 1) → ℝ | ∀ j, correlatedObservation A'' g j ≤ thr j} =
        {g | ∀ j, subObs A' id g j ≤ s - δ} := by
      ext g; simp only [Set.mem_setOf_eq, hobs, thr]
      exact forall_congr' fun j => div_le_div_iff_of_pos_right (hσp j)
    rw [this]; exact central
  have hmgf := gauss_count_mgf A'' hunit hspec'' (div_pos hK (pow_pos hσ0 2)) zp ep thr hcent
  refine le_trans ?_ hmgf
  -- pointwise comparison of counts
  haveI : IsProbabilityMeasure (standardArray (p + 1)) := Measure.pi.instIsProbabilityMeasure _
  have hint : Integrable (fun g : Fin (p + 1) → ℝ =>
      (1 + z) ^ (univ.filter (fun j => thr j < correlatedObservation A'' g j)).card)
      (standardArray (p + 1)) := by
    refine (integrable_const ((1 + z) ^ (p + 1))).mono' ?_ (Filter.Eventually.of_forall fun g => ?_)
    · have : (fun g : Fin (p + 1) → ℝ =>
          (1 + z) ^ (univ.filter (fun j => thr j < correlatedObservation A'' g j)).card) =
          fun g => ∏ j, (if thr j < correlatedObservation A'' g j then (1 + z) else 1) := by
        funext g; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [this]
      exact (Finset.measurable_prod _ fun j _ => Measurable.ite
        (measurableSet_lt measurable_const ((measurable_pi_apply j).comp
          (corrObs_measurable A''))) measurable_const measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine pow_le_pow_right₀ (by linarith) ?_
      exact (Finset.card_filter_le _ _).trans (by simp)
  refine integral_mono (?_) hint fun g => ?_
  · refine (integrable_const ((1 + z) ^ (p + 1))).mono'
      (hF.comp (subObs_measurable A' id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine pow_le_pow_right₀ (by linarith) ?_
    exact (count_le_card _ s S _).trans ((Finset.card_le_univ S).trans (by simp))
  · simp only [F]
    refine pow_le_pow_right₀ (by linarith) (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hobs]
    exact (div_lt_div_iff_of_pos_right (hσp j)).2 (by linarith [hj.2])

end Section811
end OrdinaryWildThreeHalves
