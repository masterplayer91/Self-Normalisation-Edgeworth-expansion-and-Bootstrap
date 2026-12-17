/-
  Blockwise Gaussian comparison for the moved experiment (outer step of Theorem 4.2).
  Same architecture as the inner `retained_full_d2G` (and as Debraj's Theorem 4.1): the moved
  sieve is compared with the POPULATION Gaussian; the moved lift covariance only enters through
  its `|J| × |J|` blocks (`hQJ`), so its rank (≤ 2n) plays no role. `Hv` is the full-dimensional
  covariance term (any real), charged through `blkX` against its block sieve.
-/
import SelfNormalized.Section814MovedMax
import SelfNormalized.Section814KeepG

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- **The moved sieve against the population Gaussian, blockwise.** -/
theorem moved_exact_block (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) (A A'' : Matrix (Fin p) (Fin p) ℝ)
    (Elift HJ Q : Finset (Fin p) → ℝ) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA'' : ∀ j l, ∑ m, A'' j m * A'' l m = movedCovG ν y s α β j l)
    (hdiag : ∀ l, ∑ m, A'' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) s β) ⁻¹'
          orthant (fun _ => s)) - movedEdgeW ν y s α β J| ≤ Elift J)
    (hQJ : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray p) S (correlatedObservation A'') J s -
        maskMass (standardArray p) S (correlatedObservation A) J s - HJ J| ≤ Q J)
    (hQ0 : ∀ J, 0 ≤ Q J) :
    |maskCDF (sample ν n) S (movedCols y α β) s -
        maskCDF (standardArray p) S (correlatedObservation A) s -
        corrSum S (fun J => movedCJ ν y s α β J + HJ J) k| ≤
      movedStripMax ν y s α β S + movedRest ν y s α β S k A Elift +
        ((∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |HJ J| + Q J else 0) +
          decErr S Q k) := by
  classical
  set CE := movedCJ ν y s α β
  set eE := liftOnly S Elift
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then movedEdgeW ν y s α β J else 0
  set M' := fun J => maskMass (standardArray p) S (correlatedObservation A'') J s
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A) J s
  have hdec : ∀ J, J ⊆ S → F J - M' J - CE J = 0 := fun J hJ => by
    simp only [F, M', hJ, if_true]
    rw [mask_gauss_enum A'' S J hJ, movedEdgeW,
      exact_weight ν A'' (enumJ J) _ _ hσ
        (fun j l => (hA'' _ _).trans (movedCov_enum ν y s α β _ j l).symm)
        (fun l => hdiag _) s]
    simp only [CE, movedCJ]; ring
  have hdec2 : ∀ J, J ⊆ S → J.card ≤ k + 1 → |F J - M J - (CE J + HJ J)| ≤ Q J := fun J hJ hc => by
    have h0 := hdec J hJ
    have := hQJ J hJ hc
    rw [show F J - M J - (CE J + HJ J) = M' J - M J - HJ J by linarith]; exact this
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (movedInd y s α β) J s - F J| ≤ eE J := fun J hJ hc => by
    simp only [F, eE, liftOnly, hJ, if_true]
    rw [moved_orthant_eq_mask ν y s α β S J hJ]
    exact (hlift J hJ hc).trans (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S →
      |F J - M J| ≤ (if J ⊆ S then |CE J| + (|HJ J| + Q J) else 0) := fun J hc hJ => by
    rw [if_pos hJ]
    have := hdec2 J hJ hc.le
    calc |F J - M J| = |(F J - M J - (CE J + HJ J)) + CE J + HJ J| := by ring_nf
      _ ≤ |F J - M J - (CE J + HJ J)| + |CE J| + |HJ J| := by
          refine (abs_add _ _).trans ?_; exact add_le_add_right (abs_add _ _) _
      _ ≤ _ := by linarith
  have he : ∀ J, 0 ≤ eE J := fun J => by
    simp only [eE, liftOnly]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := mask_expansion_bound ν A S (movedInd y s α β) (movedInd_measurable y s α β) s F eE
    (fun J => if J ⊆ S then |CE J| + (|HJ J| + Q J) else 0) k hF0 herr htop he
    (fun J => by have := hQ0 J; dsimp only; split_ifs <;> positivity)
  have hsplit : (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
      (if J ⊆ S then |CE J| + (|HJ J| + Q J) else 0)) =
      (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |CE J| else 0) +
      (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |HJ J| + Q J else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun J _ => ?_; split_ifs <;> ring
  have hsum : |(∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J)) - corrSum S (fun J => CE J + HJ J) k| ≤ decErr S Q k := by
    unfold corrSum decErr
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : J ⊆ S
    · simp only [h, if_true]; exact hdec2 J h hc
    · simp [F, M, maskMass, h]
  rw [hsplit] at key
  have hfit := moved_vs_lift ν y s α β S hn hD
  set R := maskCDF (sample ν n) S (movedCols y α β) s
  set ML := maskCDF (sample ν n) S (movedInd y s α β) s
  set MG := maskCDF (standardArray p) S (correlatedObservation A) s
  set Sg := ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J)
  have e : R - MG - corrSum S (fun J => CE J + HJ J) k =
      (R - ML) + (ML - (MG + Sg)) + (Sg - corrSum S (fun J => CE J + HJ J) k) := by ring
  rw [e]
  unfold movedRest
  refine (abs_add _ _).trans ?_
  refine (add_le_add_right (abs_add _ _) _).trans ?_
  linarith

/-- **The moved experiment against the full population Gaussian, blockwise.** Replaces
`moved_full` (whose full-dimensional interpolation needs a nonsingular moved covariance). -/
theorem moved_full_block (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) (A A'' : Matrix (Fin p) (Fin p) ℝ)
    (Elift HJ Q : Finset (Fin p) → ℝ) (Hv : ℝ) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA'' : ∀ j l, ∑ m, A'' j m * A'' l m = movedCovG ν y s α β j l)
    (hdiag : ∀ l, ∑ m, A'' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) s β) ⁻¹'
          orthant (fun _ => s)) - movedEdgeW ν y s α β J| ≤ Elift J)
    (hQJ : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray p) S (correlatedObservation A'') J s -
        maskMass (standardArray p) S (correlatedObservation A) J s - HJ J| ≤ Q J)
    (hQ0 : ∀ J, 0 ≤ Q J) :
    |maskCDF (sample ν n) S (movedCols y α β) s - gaussianMaxCDF A s -
        (Hv + corrSum S (movedCJ ν y s α β) k)| ≤
      movedStripMax ν y s α β S + movedRest ν y s α β S k A Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ S),
          (standardArray p).real {g | s < correlatedObservation A g j}) +
        blkX S k HJ Q Hv := by
  have h1 := moved_exact_block ν y s α β S k A A'' Elift HJ Q hn hD hσ hA'' hdiag hlift hQJ hQ0
  have h2 := mask_gap A S s
  rw [corrSum_addG] at h1
  unfold blkX
  set R := maskCDF (sample ν n) S (movedCols y α β) s
  set Mk := maskCDF (standardArray p) S (correlatedObservation A) s
  set G := gaussianMaxCDF A s
  set Cs := corrSum S (movedCJ ν y s α β) k
  set Ch := corrSum S HJ k
  have e : R - G - (Hv + Cs) = (R - Mk - (Cs + Ch)) + (Mk - G) - (Hv - Ch) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := (abs_add _ _).trans (add_le_add h1 h2)
  linarith

end Section811
end OrdinaryWildThreeHalves
