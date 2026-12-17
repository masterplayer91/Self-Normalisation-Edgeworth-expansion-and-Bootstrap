/-
  §8.11, Lemma 8.11.2, Bonferroni step: relative orthant errors on every retained intersection
  of order ≤ k+1 sum, through the Gaussian intersection sum of Theorem 4.1
  (`central_gaussian_intersection_sum`), to a relative CDF error. Combined with Theorem 4.1's
  `retained_fitted_sieve` (exceptional columns masked by `keepColumns`), this gives the fitted
  retained CDF to the masked Gaussian CDF at error `ε·C_η + rate·C'_η`.
-/
import SelfNormalized.Section811Desmooth

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.PopulationAssembly WildCountSupport.RectangleSieve

/-- Relative intersection errors add up through the Gaussian intersection sum. -/
theorem relative_block_errors {p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) {M κ K η t ε : ℝ} (data : dataClass P M κ K)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (kp : 0 < K) (ep : 0 < η) (central : η ≤ gaussianMaxCDF A t) (hε : 0 ≤ ε)
    (S : Finset (Fin p)) (F : Finset (Fin p) → ℝ) (k : ℕ)
    (rel : ∀ J ⊆ S, J.card ≤ k + 1 → |F J - upperIntersection A J t| ≤ ε * upperIntersection A J t) :
    blockErrors S F (fun J => upperIntersection A J t) k ≤
      ε * Real.exp (((1 + 1) ^ K - 1) * (-Real.log η)) := by
  classical
  have hG : ∀ J, 0 ≤ upperIntersection A J t := fun _ => measureReal_nonneg
  have step : blockErrors S F (fun J => upperIntersection A J t) k ≤
      ∑ J : Finset (Fin p), ε * upperIntersection A J t := by
    unfold blockErrors
    calc ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          (if J ⊆ S then |F J - upperIntersection A J t| else 0)
        ≤ ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
            ε * upperIntersection A J t := by
          apply sum_le_sum; intro i hi; apply sum_le_sum; intro J hJ
          have hc : J.card = i := (mem_powersetCard.mp hJ).2
          have hi' : i < k + 2 := mem_range.mp hi
          split_ifs with h
          · exact rel J h (by omega)
          · exact mul_nonneg hε (hG J)
      _ = ∑ J ∈ (range (k + 2)).biUnion (fun i => (univ : Finset (Fin p)).powersetCard i),
            ε * upperIntersection A J t := by
          rw [sum_biUnion]
          intro i _ j _ hij
          exact disjoint_left.mpr fun J h1 h2 =>
            hij ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun J _ _ => mul_nonneg hε (hG J))
  have total := central_gaussian_intersection_sum P A data fac kp zero_le_one ep central
  simp only [one_pow, one_mul] at total
  rw [← mul_sum] at step
  exact step.trans (mul_le_mul_of_nonneg_left total hε)

/-- **Retained fitted CDF vs masked Gaussian CDF under relative intersection errors.**
Theorem 4.1's sieve reduction at the formal truncation order, with every retained intersection
of order at most `truncOrder (rate n p)` compared at relative accuracy `ε` (the output of
the de-smoothing step). -/
theorem retained_fitted_relative {n p : ℕ} [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ) {M κ K η c t ε : ℝ}
    (data : dataClass P M κ K)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (kp : 0 < K) (ep : 0 < η) (central : η ≤ gaussianMaxCDF A t) (x : Rows n p)
    (ru : rate n p ≤ 1) (hε : 0 ≤ ε)
    (rel : ∀ J ⊆ keepColumns c x, J.card ≤ truncOrder (rate n p) →
      |(sample ν n).real (exceed (fun w : Vec n => fun j => column (resample x w) j) J t) -
        upperIntersection A J t| ≤ ε * upperIntersection A J t) :
    |retainedFitCDF ν c x t -
        maskCDF (standardArray p) (keepColumns c x) (correlatedObservation A) t| ≤
      (ε + rate n p) * Real.exp (((1 + Real.exp 1) ^ K - 1) * (-Real.log η)) := by
  have base := retained_fitted_sieve (c := c) P ν A data fac kp ep central x ru
  simp only at base
  have hrate : 0 < rate n p := div_pos (rpow_pos_of_pos
    (zero_lt_one.trans_le (logSize_ge_one n p)) _) (sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
  obtain ⟨size, _⟩ := trunc_order_price hrate ru
  have blk := relative_block_errors P A data fac kp ep central hε (keepColumns c x) _
    (truncOrder (rate n p) - 1) (fun J hJ hc => rel J hJ (by omega))
  haveI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have mono : Real.exp (((1 + 1) ^ K - 1) * (-Real.log η)) ≤
      Real.exp (((1 + Real.exp 1) ^ K - 1) * (-Real.log η)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (neg_nonneg.mpr (Real.log_nonpos ep.le
      (central.trans measureReal_le_one)))
    have : (1 + 1 : ℝ) ^ K ≤ (1 + Real.exp 1) ^ K :=
      Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) kp.le
    linarith
  calc _ ≤ _ := base
    _ ≤ ε * Real.exp (((1 + Real.exp 1) ^ K - 1) * (-Real.log η)) +
        rate n p * Real.exp (((1 + Real.exp 1) ^ K - 1) * (-Real.log η)) :=
        add_le_add_right (blk.trans (mul_le_mul_of_nonneg_left mono hε)) _
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
