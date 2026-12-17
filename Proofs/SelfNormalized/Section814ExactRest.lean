/-
  The strip-free sieve error `exactRest` (lift errors only, top-level corrections, Bonferroni level),
  explicitly: the analogues of `liftErr_sum_le` and `exactErrD_le` with the per-intersection
  hypothesis on the lift error alone (the strip is paid once, at the maximum, by (W4)).
-/
import SelfNormalized.Section814Marked

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem liftOnly_sum_le (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ)
    (S : Finset (Fin (p + 1))) (k : ℕ) (Elift : Finset (Fin (p + 1)) → ℝ)
    (A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    {Kq σ0 C η δ E a : ℝ} (hσ0 : 0 < σ0) (hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A'' j m ^ 2)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (hK : 0 < Kq) (hC : 0 ≤ C) (ep : 0 < η) (hδ : 0 < δ) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ})
    (hJ : ∀ J, J ⊆ S → J.card ≤ k + 1 → |Elift J| ≤
      E * (C ^ J.card * (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a) :
    ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
      liftOnly S Elift J ≤
      E * exp (((1 + C) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) + a * ((p : ℝ) + 2) ^ (k + 1) := by
  classical
  have hrel := relative_sieve_sum A'' hσ0 hdiag hspec hK hC ep hδ S k central
  have hcard := card_sieve_le p k
  have hpt : ∀ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
      liftOnly S Elift J ≤
      E * (C ^ i * ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard i,
        (if J ⊆ S then (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j} else 0)) +
      a * (((univ : Finset (Fin (p + 1))).powersetCard i).card : ℝ) := by
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum, show a * (((univ : Finset (Fin (p + 1))).powersetCard i).card : ℝ) =
      ∑ _J ∈ (univ : Finset (Fin (p + 1))).powersetCard i, a by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJm => ?_
    have hc : J.card = i := (Finset.mem_powersetCard.1 hJm).2
    unfold liftOnly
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

theorem exactRest_le (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (p + 1)) (s : ℝ)
    (S : Finset (Fin (p + 1))) (k : ℕ) (A' A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Elift : Finset (Fin (p + 1)) → ℝ)
    {Kq σ0 η δ z c : ℝ} (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c)
    {Kq' σ0' C η' δ' E a : ℝ} (hσ0' : 0 < σ0') (hdiag' : ∀ j, σ0' ^ 2 ≤ ∑ m, A'' j m ^ 2)
    (hspec' : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤ Kq' * ∑ j, u j ^ 2)
    (hK' : 0 < Kq') (hC : 0 ≤ C) (ep' : 0 < η') (hδ' : 0 < δ') (hE : 0 ≤ E) (ha : 0 ≤ a)
    (central' : η' ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ'})
    (hJ : ∀ J, J ⊆ S → J.card ≤ k + 1 → |Elift J| ≤
      E * (C ^ J.card * (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a) :
    exactRest ν d y s S k A' Elift ≤
      2 * (E * exp (((1 + C) ^ (Kq' / σ0' ^ 2) - 1) * (-log η')) + a * ((p : ℝ) + 2) ^ (k + 1)) +
      (c * ∫ x, (cubW ν x + highW ν d x) ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ (k + 1)) +
      2 * (exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) / z ^ (k + 1)) := by
  unfold exactRest
  have h1 := liftOnly_sum_le ν y s S k Elift A'' hσ0' hdiag' hspec' hK' hC ep' hδ' hE ha central' hJ
  have h2 := topCorr_le ν d y s A' H hz hc k
  have h3 := level_le A' H.hσ0 H.hdiag H.hspec H.hK hz H.hη H.hδ S (k + 1) H.central
  have h4 := topS_le S (edgeCJd ν d y s) (k + 1)
  linarith

end Section811
end OrdinaryWildThreeHalves
