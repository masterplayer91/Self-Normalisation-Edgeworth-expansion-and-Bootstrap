/-
  §8.12, the signed sieve for an arbitrary measurable column map `X : Ω → Vec p` under a
  probability measure (used for the moved experiment, where the columns are shifted by a row sum).
  With exact per-intersection weights `F J = (Gaussian exceedance of A') + CE J` the
  masked CDF equals the masked Gaussian CDF plus `corrSum S CE k`, up to the per-intersection
  errors, the top-level corrections and the Bonferroni level term (`mask_exact_gen`).
-/
import SelfNormalized.Section812Inner

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {p : ℕ}

theorem mask_signed_sieve_gen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Vec p) (xm : ∀ j, Measurable fun a => X a j)
    (A : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) (t : ℝ) (F : Finset (Fin p) → ℝ)
    (k : ℕ) :
    |maskCDF μ S X t -
        (maskCDF (standardArray p) S (correlatedObservation A) t +
          ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
            (F J - maskMass (standardArray p) S (correlatedObservation A) J t))| ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        |maskMass μ S X J t - F J|) +
        levelF (fun J => maskMass μ S X J t) (k + 1) +
        levelF (fun J => maskMass (standardArray p) S (correlatedObservation A) J t) (k + 1) := by
  classical
  set γ := standardArray p
  haveI : IsProbabilityMeasure γ := Measure.pi.instIsProbabilityMeasure _
  set Y := correlatedObservation A
  have ym : ∀ j, Measurable (fun g => Y g j) := fun j => by
    simp only [Y]; unfold correlatedObservation; fun_prop
  set P := atoms μ (maskPattern S X t)
  set G := atoms γ (maskPattern S Y t)
  have h := signed_sieve P G (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) F k
  have iP : intersection P = fun J => maskMass μ S X J t :=
    funext fun J => mask_atoms μ S X xm J t
  have iG : intersection G = fun J => maskMass γ S Y J t := funext fun J => mask_atoms γ S Y ym J t
  have eP : P ∅ = maskCDF μ S X t := mask_atom_empty μ S X t
  have eG : G ∅ = maskCDF γ S Y t := mask_atom_empty γ S Y t
  rw [iP, iG, eP, eG] at h
  exact h

/-- **Generic exact sieve.** -/
theorem mask_exact_gen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Vec p) (xm : ∀ j, Measurable fun a => X a j)
    (A : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) (t : ℝ) (F CE e : Finset (Fin p) → ℝ)
    (k : ℕ) (hF0 : ∀ J, ¬ J ⊆ S → F J = 0)
    (herr : ∀ J, J ⊆ S → J.card ≤ k + 1 → |maskMass μ S X J t - F J| ≤ e J)
    (hexact : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      F J = maskMass (standardArray p) S (correlatedObservation A) J t + CE J)
    (he : ∀ J, 0 ≤ e J) :
    |maskCDF μ S X t - maskCDF (standardArray p) S (correlatedObservation A) t -
        corrSum S CE k| ≤
      2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), |CE J|) +
        2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A) J t)
          (k + 1) := by
  classical
  set Pm := fun J => maskMass μ S X J t
  set Gm := fun J => maskMass (standardArray p) S (correlatedObservation A) J t
  have base := mask_signed_sieve_gen μ X xm A S t F k
  have hPF : ∀ i ∈ range (k + 2), ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |Pm J - F J| ≤ e J := by
    intro i hi J hJ
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hS : J ⊆ S
    · exact herr J hS hc
    · have : Pm J = 0 := by simp only [Pm, maskMass, if_neg hS]
      rw [this, hF0 J hS, sub_zero, abs_zero]; exact he J
  have s1 : ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |Pm J - F J| ≤
      ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun J hJ => hPF i hi J hJ
  have s2 : levelF Pm (k + 1) ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), |CE J|) + levelF Gm (k + 1) := by
    unfold levelF
    have hmem : k + 1 ∈ range (k + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have sub := Finset.single_le_sum (f := fun i => ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      e J) (fun i _ => Finset.sum_nonneg fun J _ => he J) hmem
    have pt : ∀ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Pm J ≤ e J + |CE J| + Gm J := by
      intro J hJ
      have hc := (Finset.mem_powersetCard.mp hJ).2
      by_cases hS : J ⊆ S
      · have a := herr J hS hc.le
        have b := hexact J hS hc.le
        have := abs_le.mp a
        have := le_abs_self (CE J)
        simp only [Pm, Gm] at *
        linarith
      · have : Pm J = 0 := by simp only [Pm, maskMass, if_neg hS]
        have : Gm J = 0 := by simp only [Gm, maskMass, if_neg hS]
        linarith [he J, abs_nonneg (CE J)]
    calc ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Pm J
        ≤ ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), (e J + |CE J| + Gm J) :=
          Finset.sum_le_sum pt
      _ = (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), e J) +
          (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), |CE J|) +
          ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Gm J := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  have hsum : (∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - Gm J)) = corrSum S CE k := by
    unfold corrSum
    refine Finset.sum_congr rfl fun i hi => congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hS : J ⊆ S
    · simp only [hS, if_true, hexact J hS hc, Gm]; ring
    · have : Gm J = 0 := by simp only [Gm, maskMass, if_neg hS]
      simp only [hS, if_false, hF0 J hS, this, sub_zero]
  rw [hsum] at base
  have e : maskCDF μ S X t - maskCDF (standardArray p) S (correlatedObservation A) t -
      corrSum S CE k = maskCDF μ S X t - (maskCDF (standardArray p) S (correlatedObservation A) t +
        corrSum S CE k) := by ring
  rw [e]
  refine base.trans ?_
  show (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |Pm J - F J|) +
    levelF Pm (k + 1) + levelF Gm (k + 1) ≤ _
  linarith

end Section811
end OrdinaryWildThreeHalves
