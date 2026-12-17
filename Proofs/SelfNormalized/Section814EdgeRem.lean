/-
  GAP 6, part 6: the [18, D.4] cubic comparison remainder `edgeRem` split by AM-GM into the
  second-order block majorant `blkT2` of the lift perturbation (a quadratic form in the
  perturbation, `sum_blkT2_le`) and the squared cubic mass `highRem`.
-/
import SelfNormalized.Section814ILRQ
import SelfNormalized.Section814InnerOfData
import SelfNormalized.Section814BlockSum

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem sum_enumJ (J : Finset (Fin p)) (f : Fin p → ℝ) :
    ∑ l, f (enumJ J l) = ∑ j ∈ J, f j := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl]
  rw [Finset.sum_map]
  rfl

theorem arrCov_gv (ν : ProbabilityMeasure ℝ) {k : ℕ} (Ar Rr : Fin k → Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (j l : Fin k) : arrCov (gvA ν Ar Rr) (gvB ν Rr) j l = liftCov ν Ar Rr j l := by
  unfold arrCov gvA gvB liftCov
  refine sum_congr rfl fun i _ => ?_
  have h := Real.sq_sqrt hσ
  set σ := Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
  have e : σ * Rr j i * (σ * Rr l i) = σ ^ 2 * (Rr j i * Rr l i) := by ring
  rw [e, h]; ring

theorem blockDev_eq (ν : ProbabilityMeasure ℝ) (y : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (J : Finset (Fin p))
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) :
    blockDev A J (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) (gvB ν (liftR y (enumJ J) s)) =
      blockNorm (liftDelta ν y A s) J := by
  unfold blockDev blockNorm
  simp only [arrCov_gv ν _ _ hσ, liftCov_enum]
  rw [← sum_enumJ J]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_enumJ J]
  rfl

theorem blockG_le_one (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (s : ℝ) :
    blockG A J s ≤ 1 := by
  unfold blockG maskMass
  rw [if_pos (subset_univ J)]
  haveI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  exact measureReal_le_one

theorem logW_ge_one (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (s : ℝ) :
    1 ≤ logW (blockG A J s) := by
  unfold logW
  have h1 := blockG_le_one A J s
  have h0 := blockG_nonneg A J s
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  · have : 0 ≤ Real.log (1 / blockG A J s) :=
      Real.log_nonneg (by rw [le_div_iff₀ h]; linarith)
    linarith

/-- **AM-GM split of the cubic comparison remainder.** -/
theorem edgeRem_le (ν : ProbabilityMeasure ℝ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p))
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    {η : ℝ} (hη : 0 < η) :
    edgeRem ν Cb A y s J ≤ η / 2 * blkT2 Cb A (liftDelta ν y A s) s J +
      1 / (2 * η) * highRem ν Cb A y s J := by
  unfold edgeRem blkT2 highRem
  rw [blockDev_eq ν y A s J hσ]
  set M := cubMass (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) (gvB ν (liftR y (enumJ J) s))
    (edgeκ ν)
  set N := blockNorm (liftDelta ν y A s) J
  set W := logW (blockG A J s)
  set G := blockG A J s
  have hW : 1 ≤ W := logW_ge_one A J s
  have hG : 0 ≤ G := blockG_nonneg A J s
  have hC : 0 ≤ Cb ^ J.card := pow_nonneg hCb _
  have hM : 0 ≤ M := cubMass_nonneg _ _ _
  have hN : 0 ≤ N := blockNorm_nonneg _ _
  have hsW : Real.sqrt W ^ 2 = W := Real.sq_sqrt (by linarith)
  have hsW0 : 0 ≤ Real.sqrt W := Real.sqrt_nonneg _
  -- M N W^{5/2} ≤ η/2 N² W² + 1/(2η) M² W³
  have key : M * N * (W ^ 2 * Real.sqrt W) ≤ η / 2 * (N ^ 2 * W ^ 2) + 1 / (2 * η) * (M ^ 2 * W ^ 3) := by
    have h := sq_nonneg (η * N * W - M * W * Real.sqrt W)
    have e : (M * W * Real.sqrt W) ^ 2 = M ^ 2 * W ^ 3 := by
      rw [mul_pow, mul_pow, hsW]; ring
    rw [show η / 2 * (N ^ 2 * W ^ 2) + 1 / (2 * η) * (M ^ 2 * W ^ 3) =
      ((η * N * W) ^ 2 + (M * W * Real.sqrt W) ^ 2) / (2 * η) by rw [e]; field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hCG : 0 ≤ Cb ^ J.card * G := mul_nonneg hC hG
  calc Cb ^ J.card * M * N * W ^ 2 * Real.sqrt W * G
      = (Cb ^ J.card * G) * (M * N * (W ^ 2 * Real.sqrt W)) := by ring
    _ ≤ (Cb ^ J.card * G) * (η / 2 * (N ^ 2 * W ^ 2) + 1 / (2 * η) * (M ^ 2 * W ^ 3)) :=
        mul_le_mul_of_nonneg_left key hCG
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
