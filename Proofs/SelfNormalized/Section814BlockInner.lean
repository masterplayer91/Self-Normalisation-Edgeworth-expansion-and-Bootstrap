/-
  Entry bounds for the lift covariance perturbation `Δ = liftCovG(y, s) - AAᵀ` used by the
  blockwise comparison: a global bound from the column normalization, and the kept-column bound
  from the sample correlation (`hcorr`) and the column size `M₁`.
-/
import SelfNormalized.Section814BlockSum
import SelfNormalized.Section814CorrReduce

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem colA_sq_le_one (y : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2) (i : Fin n) :
    colA y j i ^ 2 ≤ 1 := by
  rw [← colA_sq_sum y j hD]
  exact Finset.single_le_sum (f := fun i => colA y j i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem corrS_abs_le_one (y : Rows n p) (j l : Fin p) (hDj : 0 < ∑ i, dev y i j ^ 2)
    (hDl : 0 < ∑ i, dev y i l ^ 2) : |corrS y j l| ≤ 1 := by
  unfold corrS
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (colA y j) (colA y l)
  rw [colA_sq_sum y j hDj, colA_sq_sum y l hDl, mul_one] at hcs
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hcs])

theorem pop_abs_le_one (A : Matrix (Fin p) (Fin p) ℝ) (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (j l : Fin p) : |∑ m, A j m * A l m| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (A j) (A l)
  rw [hunit j, hunit l, mul_one] at hcs
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hcs])

/-- **Global entry bound** for the lift covariance perturbation. -/
theorem liftDelta_global (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (j l : Fin p) :
    |liftCovG ν y s j l - ∑ m, A j m * A l m| ≤
      2 + (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 / 4)) := by
  have h1 := liftCov_entry_le ν y s j l zero_le_one (colA_sq_le_one y j (hD j))
    (colA_sq_le_one y l (hD l)) (hD j) (hD l)
  rw [Real.sqrt_one, mul_one, mul_one] at h1
  have h2 := corrS_abs_le_one y j l (hD j) (hD l)
  have h3 := pop_abs_le_one A hunit j l
  calc |liftCovG ν y s j l - ∑ m, A j m * A l m|
      = |(liftCovG ν y s j l - corrS y j l) + corrS y j l - ∑ m, A j m * A l m| := by ring_nf
    _ ≤ |liftCovG ν y s j l - corrS y j l| + |corrS y j l| + |∑ m, A j m * A l m| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add_right (abs_add _ _) _
    _ ≤ _ := by linarith

/-- **Kept-column entry bound** for the lift covariance perturbation. -/
theorem liftDelta_kept (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) {ε M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M₁) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    (hcorr : ∀ j ∈ S, ∀ l ∈ S, |corrS y j l - ∑ m, A j m * A l m| ≤ ε) :
    ∀ j ∈ S, ∀ l ∈ S, |liftCovG ν y s j l - ∑ m, A j m * A l m| ≤
      ε + (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| * Real.sqrt M₁ +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4)) := fun j hj l hl => by
  have h1 := liftCov_entry_le ν y s j l hM₁ (hM j hj) (hM l hl) (hD j) (hD l)
  have h2 := hcorr j hj l hl
  calc |liftCovG ν y s j l - ∑ m, A j m * A l m|
      = |(liftCovG ν y s j l - corrS y j l) + (corrS y j l - ∑ m, A j m * A l m)| := by ring_nf
    _ ≤ _ := (abs_add _ _).trans (by linarith)

/-- Block smallness condition of `BlockD4Second` from an entry bound. -/
theorem hsmall_of {ε ω c₀ : ℝ} (hε : 0 ≤ ε) (hω : 0 ≤ ω) (A Δ : Matrix (Fin p) (Fin p) ℝ)
    (S : Finset (Fin p)) (k : ℕ) (s : ℝ) (hΔS : ∀ j ∈ S, ∀ l ∈ S, |Δ j l| ≤ ε)
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (hc : ((k + 1 : ℕ) : ℝ) ^ 2 * ε * (ω * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀) :
    ∀ J, J ⊆ S → J.card ≤ k + 1 → blockNorm Δ J * logW (blockG A J s) ≤ c₀ := fun J hJ hc' => by
  have hb := blockNorm_le Δ J (fun j hj l hl => hΔS j (hJ hj) l (hJ hl))
  have hJk : (J.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hc'
  have hJ0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  have h1 : blockNorm Δ J ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ε :=
    hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ0 hJk 2) hε)
  have h2 : logW (blockG A J s) ≤ ω * (1 + ((k + 1 : ℕ) : ℝ)) :=
    (hW J).trans (mul_le_mul_of_nonneg_left (by linarith) hω)
  calc blockNorm Δ J * logW (blockG A J s)
      ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * ε) * (ω * (1 + ((k + 1 : ℕ) : ℝ))) :=
        mul_le_mul h1 h2 (hW0 J) (by positivity)
    _ ≤ c₀ := by linarith

/-- **The block fields of the inner chain from [18, D.4].** For the lift covariance at `y`,
with `HJ = HJf`, `Q = blkT2`: the block hypothesis `hQJ` holds and the block error is explicit. -/
theorem inner_block_fields {κ K c₀ Cb ε E ω : ℝ} (hD1 : BlockD4First κ K Cb)
    (hD2 : BlockD4Second κ K c₀ Cb) (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω)
    (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (hs : 0 ≤ s)
    (A A' Bm Δ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hΔ : ∀ j l, Δ j l = liftCovG ν y s j l - ∑ a, A j a * A l a)
    (S : Finset (Fin p)) (k : ℕ)
    (hΔS : ∀ j ∈ S, ∀ l ∈ S, |Δ j l| ≤ ε) (hΔE : ∀ j l, |Δ j l| ≤ E)
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (hc : ((k + 1 : ℕ) : ℝ) ^ 2 * ε * (ω * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀) :
    (∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray p) S (correlatedObservation A') J s -
        maskMass (standardArray p) S (correlatedObservation A) J s -
        HJf lam (-(s • ones p)) Bm Δ J| ≤ blkT2 Cb A Δ s J) ∧
    (∀ J, 0 ≤ blkT2 Cb A Δ s J) ∧
    blkX S k (HJf lam (-(s • ones p)) Bm Δ) (blkT2 Cb A Δ s)
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones p)) Bm j l) / 2) ≤
      ε * ω * blockSum A s (8 * Cb) ((univ : Finset (Fin p)).powersetCard (k + 1)) +
        2 * (ω ^ 2 * ∑ j ∈ S, ∑ l ∈ S, Δ j l ^ 2 * pairW A s (16 * Cb) j l) +
        ε * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => k + 1 < J.card)) +
        E * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) := by
  have hΔ' : ∀ j l, Δ j l = ∑ a, A' j a * A' l a - ∑ a, A j a * A l a := fun j l => by
    rw [hΔ, hA']
  refine ⟨hQJ_of_D4 hD2 A A' Bm lam hP Δ hΔ' S k s hs
      (hsmall_of hε hω A Δ S k s hΔS hW0 hW hc),
    fun J => blkT2_nonneg hCb A Δ s J,
    blkX_explicit2 hD1 hCb hε hεE hω A Bm Δ lam hP S k s hs hΔS hΔE hW0 hW⟩

end Section811
end OrdinaryWildThreeHalves
