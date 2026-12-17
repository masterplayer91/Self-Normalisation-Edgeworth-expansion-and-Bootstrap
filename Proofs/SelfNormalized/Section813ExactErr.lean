/-
  The total sieve error `exactErrD` of the order-`d` retained comparison, made explicit.
  * `level_le`: the Bonferroni level `levelF (maskMass …) (k+1) ≤ exp(…)/z^{k+1}`;
  * `card_sieve_le`: `Σ_{i ≤ k+1} #{|J| = i} ≤ (p+2)^{k+1}`;
  * `liftErr_sum_le`: per-intersection errors of the form `E · Cᵏ · P(J exceeds) + a` sum to
    `E · exp(…) + a (p+2)^{k+1}`;
  * `exactErrD_le`: the three pieces together.
-/
import SelfNormalized.Section813LiftSum

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- **Bonferroni level term.** -/
theorem level_le (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    {Kq σ0 z η s δ : ℝ} (hσ0 : 0 < σ0) (hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A' j m ^ 2)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (hK : 0 < Kq) (hz : 0 < z) (ep : 0 < η) (hδ : 0 < δ) (S : Finset (Fin (p + 1))) (m : ℕ)
    (central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A' id g j ≤ s - δ}) :
    levelF (fun J => maskMass (standardArray (p + 1)) S (correlatedObservation A') J s) m ≤
      exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) / z ^ m := by
  classical
  haveI : IsProbabilityMeasure (stdPi (Fin (p + 1))) := Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (standardArray (p + 1)) := Measure.pi.instIsProbabilityMeasure _
  have hV := subObs_measurable A' id
  have hE' : ∀ J, Integrable (fun g => if J ⊆ S then exInd (subObs A' id) s J g else 0)
      (stdPi (Fin (p + 1))) := fun J => by
    by_cases h : J ⊆ S
    · simp only [h, if_true]
      exact (integrable_const (1 : ℝ)).mono' (exInd_measurable hV s J).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg _ s J g)]; exact exInd_le_one _ s J g)
    · simp only [h, if_false]; exact integrable_zero _ _ _
  have hle : ∀ J ∈ (univ : Finset (Fin (p + 1))).powersetCard m,
      maskMass (standardArray (p + 1)) S (correlatedObservation A') J s ≤
        ∫ g, (if J ⊆ S then exInd (subObs A' id) s J g else 0) ∂(stdPi (Fin (p + 1))) := by
    intro J _
    unfold maskMass
    by_cases h : J ⊆ S
    · simp only [h, if_true]
      rw [← exceed_real_eq_integral A' s J]
      refine measureReal_mono (fun g hg j hj => (hg j hj).le) (measure_ne_top _ _)
    · simp [h]
  unfold levelF
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← integral_finset_sum _ fun J _ => hE' J]
  have hzm : 0 < z ^ m := pow_pos hz m
  have hpt : ∀ g, ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard m,
      (if J ⊆ S then exInd (subObs A' id) s J g else 0) ≤
        (1 + z) ^ exCount (subObs A' id) s S g / z ^ m := fun g => by
    rw [count_univ, le_div_iff₀ hzm]
    exact choose_mul_pow_le _ m hz.le
  have hint : Integrable (fun g => (1 + z) ^ exCount (subObs A' id) s S g / z ^ m)
      (stdPi (Fin (p + 1))) := by
    refine ((integrable_const ((1 + z) ^ S.card)).mono'
      (pow_count_measurable hV s S _).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)).div_const _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by linarith) (count_le_card _ s S g)
  refine (integral_mono (integrable_finset_sum _ fun J _ => hE' J) hint hpt).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right (obs_count_mgf A' hσ0 hdiag hspec hK hz.le ep hδ S central)
    hzm.le

theorem card_sieve_le (p k : ℕ) :
    (∑ i ∈ range (k + 2), (((univ : Finset (Fin (p + 1))).powersetCard i).card : ℝ)) ≤
      ((p : ℝ) + 2) ^ (k + 1) := by
  have e : ((p : ℝ) + 2) = (p + 1 : ℕ) + 1 := by push_cast; ring
  rw [e, add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  have hc : (((p + 1).choose i : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast Nat.choose_le_pow (p + 1) i
  have hd : (1 : ℝ) ≤ ((k + 1).choose i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).ne'
  nlinarith [pow_nonneg (Nat.cast_nonneg (p + 1) : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ)) i]

/-- **Summing lift and strip errors.** -/
theorem liftErr_sum_le (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ)
    (S : Finset (Fin (p + 1))) (k : ℕ) (Elift : Finset (Fin (p + 1)) → ℝ)
    (A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    {Kq σ0 C η δ E a : ℝ} (hσ0 : 0 < σ0) (hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A'' j m ^ 2)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (hK : 0 < Kq) (hC : 0 ≤ C) (ep : 0 < η) (hδ : 0 < δ) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ})
    (hJ : ∀ J, J ⊆ S → J.card ≤ k + 1 → |stripE ν y s J| + |Elift J| ≤
      E * (C ^ J.card * (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a) :
    ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
      liftErrD ν y s S Elift J ≤
      E * exp (((1 + C) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) + a * ((p : ℝ) + 2) ^ (k + 1) := by
  classical
  have hrel := relative_sieve_sum A'' hσ0 hdiag hspec hK hC ep hδ S k central
  have hcard := card_sieve_le p k
  have hpt : ∀ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
      liftErrD ν y s S Elift J ≤
      E * (C ^ i * ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
        (if J ⊆ S then (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} else 0)) +
      a * (((univ : Finset (Fin (p + 1))).powersetCard i).card : ℝ) := by
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum, show a * (((univ : Finset (Fin (p + 1))).powersetCard i).card : ℝ) =
      ∑ _J ∈ (univ : Finset (Fin (p + 1))).powersetCard i, a by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJm => ?_
    have hc : J.card = i := (Finset.mem_powersetCard.1 hJm).2
    unfold liftErrD
    by_cases h : J ⊆ S
    · simp only [h, if_true, smul_eq_mul]
      have := hJ J h (by rw [hc]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      rw [hc] at this
      linarith
    · simp only [h, if_false, smul_eq_mul, mul_zero, zero_add]
      exact ha
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hrel hE) (mul_le_mul_of_nonneg_left hcard ha)

/-- **The total sieve error, explicitly.** `A'` factors the lifted covariance (tails, level term),
`A''` factors the smoothed lifted covariance (relative lift errors). -/
theorem exactErrD_le (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (p + 1)) (s : ℝ)
    (S : Finset (Fin (p + 1))) (k : ℕ) (A' A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Elift : Finset (Fin (p + 1)) → ℝ)
    {Kq σ0 η δ z c : ℝ} (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c)
    {Kq' σ0' C η' δ' E a : ℝ} (hσ0' : 0 < σ0') (hdiag' : ∀ j, σ0' ^ 2 ≤ ∑ m, A'' j m ^ 2)
    (hspec' : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤ Kq' * ∑ j, u j ^ 2)
    (hK' : 0 < Kq') (hC : 0 ≤ C) (ep' : 0 < η') (hδ' : 0 < δ') (hE : 0 ≤ E) (ha : 0 ≤ a)
    (central' : η' ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ'})
    (hJ : ∀ J, J ⊆ S → J.card ≤ k + 1 → |stripE ν y s J| + |Elift J| ≤
      E * (C ^ J.card * (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a) :
    exactErrD ν d y s S k A' Elift ≤
      2 * (E * exp (((1 + C) ^ (Kq' / σ0' ^ 2) - 1) * (-log η')) + a * ((p : ℝ) + 2) ^ (k + 1)) +
      (c * ∫ x, (cubW ν x + highW ν d x) ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ (k + 1)) +
      2 * (exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) / z ^ (k + 1)) := by
  unfold exactErrD
  have h1 := liftErr_sum_le ν y s S k Elift A'' hσ0' hdiag' hspec' hK' hC ep' hδ' hE ha central' hJ
  have h2 := topCorr_le ν d y s A' H hz hc k
  have h3 := level_le A' H.hσ0 H.hdiag H.hspec H.hK hz H.hη H.hδ S (k + 1) H.central
  linarith

end Section811
end OrdinaryWildThreeHalves
