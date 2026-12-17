/-
  Summing relative per-intersection errors over the sieve.
  * `obs_count_mgf`: count generating function of `A' g` directly (square factor `A'`);
  * `sieve_count_le`: `Σ_{i ≤ k+1} Cⁱ Σ_{|J| = i, J ⊆ S} 1{J exceeds} ≤ (1+C)^N` pointwise;
  * `relative_sieve_sum`: `Σ_{i ≤ k+1} Cⁱ Σ_{|J| = i, J ⊆ S} P(∀ j ∈ J, s ≤ (A'g)ⱼ) ≤
    exp(((1+C)^{K/σ₀²} − 1) log(1/η))`;
  * `orthantMass_eq_obs`: the precision integral `gaussianOrthantMass H` of a per-intersection lift
    bound (`H Rm = 1`, `Rm` the `J`-block of `A'A'ᵀ`) is `P(∀ j ∈ J, s ≤ (A'g)ⱼ)`.
  So relative lift errors `E · Cᵏ · gaussianOrthantMass H_J` sum to `E · exp(...)`.
-/
import SelfNormalized.Section813WeightL2

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)

variable {p : ℕ}

/-- **Count generating function of `A' g`.** -/
theorem obs_count_mgf (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    {Kq σ0 z η s δ : ℝ} (hσ0 : 0 < σ0) (hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A' j m ^ 2)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (hK : 0 < Kq) (zp : 0 ≤ z) (ep : 0 < η) (hδ : 0 < δ) (S : Finset (Fin (p + 1)))
    (central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A' id g j ≤ s - δ}) :
    ∫ g, (1 + z) ^ exCount (subObs A' id) s S g ∂(stdPi (Fin (p + 1))) ≤
      exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) := by
  classical
  set F : (Fin (p + 1) → ℝ) → ℝ := fun v => (1 + z) ^ exCount (fun v : Fin (p + 1) → ℝ => v) s S v
  have hF : Measurable F := pow_count_measurable measurable_id s S _
  change ∫ g, F (subObs A' id g) ∂(stdPi (Fin (p + 1))) ≤ _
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


theorem sieve_count_le {X : Type*} (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (k : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (x : X) :
    ∑ i ∈ range (k + 2), C ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (if J ⊆ S then exInd V s J x else 0) ≤ (1 + C) ^ exCount V s S x := by
  simp_rw [count_univ]
  set N := exCount V s S x
  set f : ℕ → ℝ := fun i => C ^ i * (N.choose i : ℝ)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  have hpow : (1 + C) ^ N = ∑ i ∈ range (N + 1), f i := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, one_pow, mul_one]
  rw [hpow]
  set M := max (k + 2) (N + 1)
  calc ∑ i ∈ range (k + 2), f i ≤ ∑ i ∈ range M, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.2 (le_max_left _ _))
          fun i _ _ => hf0 i
    _ = ∑ i ∈ range (N + 1), f i := by
        refine (Finset.sum_subset (Finset.range_subset.2 (le_max_right _ _)) fun i hi hni => ?_).symm
        have : N < i := by
          rw [Finset.mem_range] at hni; omega
        simp only [f, Nat.choose_eq_zero_of_lt this, Nat.cast_zero, mul_zero]

theorem exceed_real_eq_integral (A' : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (J : Finset (Fin p)) :
    (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A' id g j} =
      ∫ g, exInd (subObs A' id) s J g ∂(stdPi (Fin p)) := by
  have hm : MeasurableSet {g : Fin p → ℝ | ∀ j ∈ J, s ≤ subObs A' id g j} :=
    mset_all J (fun j => {g | s ≤ subObs A' id g j})
      fun j => measurableSet_le measurable_const ((measurable_pi_apply j).comp (subObs_measurable A' id))
  rw [← integral_indicator_one hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [exInd, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]

/-- **Relative errors sum over the sieve.** -/
theorem relative_sieve_sum (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    {Kq σ0 C η s δ : ℝ} (hσ0 : 0 < σ0) (hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A' j m ^ 2)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (hK : 0 < Kq) (hC : 0 ≤ C) (ep : 0 < η) (hδ : 0 < δ) (S : Finset (Fin (p + 1))) (k : ℕ)
    (central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A' id g j ≤ s - δ}) :
    ∑ i ∈ range (k + 2), C ^ i * ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
      (if J ⊆ S then (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A' id g j} else 0) ≤
      exp (((1 + C) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) := by
  classical
  haveI : IsProbabilityMeasure (stdPi (Fin (p + 1))) := Measure.pi.instIsProbabilityMeasure _
  have hV := subObs_measurable A' id
  have hE : ∀ J, Integrable (exInd (subObs A' id) s J) (stdPi (Fin (p + 1))) := fun J =>
    (integrable_const (1 : ℝ)).mono' (exInd_measurable hV s J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg _ s J g)]; exact exInd_le_one _ s J g)
  have hE' : ∀ J, Integrable (fun g => if J ⊆ S then exInd (subObs A' id) s J g else 0)
      (stdPi (Fin (p + 1))) := fun J => by
    by_cases h : J ⊆ S
    · simp only [h, if_true]; exact hE J
    · simp only [h, if_false]; exact integrable_zero _ _ _
  have hL : ∑ i ∈ range (k + 2), C ^ i * ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
      (if J ⊆ S then (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A' id g j} else 0) =
      ∫ g, ∑ i ∈ range (k + 2), C ^ i * ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
        (if J ⊆ S then exInd (subObs A' id) s J g else 0) ∂(stdPi (Fin (p + 1))) := by
    rw [integral_finset_sum _ fun i _ => (integrable_finset_sum _ fun J _ => hE' J).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finset_sum _ fun J _ => hE' J]
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J ⊆ S
    · simp only [h, if_true]; exact exceed_real_eq_integral A' s J
    · simp [h]
  rw [hL]
  have hcnt := obs_count_mgf A' (z := C) hσ0 hdiag hspec hK hC ep hδ S central
  refine le_trans (integral_mono ?_ ?_ fun g => sieve_count_le _ s S k hC g) hcnt
  · exact integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun J _ => hE' J).const_mul _
  · refine (integrable_const ((1 + C) ^ S.card)).mono'
      (pow_count_measurable hV s S _).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (count_le_card _ s S g)

/-- **The precision integral of a lift bound is a Gaussian intersection probability.** -/
theorem orthantMass_eq_obs (A' : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (H Rm : Matrix (Fin J.card) (Fin J.card) ℝ)
    (hRm : ∀ j l, Rm j l = ∑ m, A' (enumJ J j) m * A' (enumJ J l) m) (pd : Rm.PosDef)
    (hinv : H * Rm = 1) (s : ℝ) :
    WildOrthantGeometry.gaussianOrthantMass H (fun _ => s) =
      (stdPi (Fin p)).real {g | ∀ j ∈ J, s ≤ subObs A' id g j} := by
  have hH : H = Rm⁻¹ := (Matrix.inv_eq_left_inv hinv).symm
  set B : Matrix (Fin J.card) (Fin p) ℝ := fun l m => A' (enumJ J l) m
  have fac : B * B.transpose = Rm := by
    ext j l; rw [hRm]; simp [B, Matrix.mul_apply]
  have h := gaussian_factor_precision B Rm fac pd (fun _ => s)
  rw [hH, ← h, map_measureReal_apply (measurable_factor B) (WildOrthantGeometry.orthant_meas _)]
  congr 1
  ext g
  simp only [Set.mem_preimage, WildOrthantGeometry.orthant, Set.mem_setOf_eq]
  rw [forall_mem_enum J (fun j => s ≤ subObs A' id g j)]
  rfl

end Section811
end OrdinaryWildThreeHalves
