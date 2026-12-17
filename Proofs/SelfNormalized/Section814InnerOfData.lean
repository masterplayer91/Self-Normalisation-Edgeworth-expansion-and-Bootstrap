/-
  The per-level inner hypotheses `RetainedLinHypG` built from data: the square factor of the
  lift covariance, the canonical lift errors `liftErrC`, the lift perturbation
  `Δ u = liftCovG(u) - AAᵀ`, and the block fields from [18, D.4] (`inner_block_fields`).
-/
import SelfNormalized.Section814LiftFactor

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- The lift covariance perturbation against the population. -/
def liftDelta {p : ℕ} (ν : ProbabilityMeasure ℝ) (y : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) :
    ℝ → Matrix (Fin p) (Fin p) ℝ :=
  fun u j l => liftCovG ν y u j l - ∑ a, A j a * A l a

/-- Pointwise: `S((a+mr)² + σ²r²) − σ²a² = (ma + Sr)²` with `S = σ² + m²`. -/
theorem lift_diag_pt (a r m σ2 : ℝ) (hσ : 0 < σ2) :
    σ2 / (σ2 + m ^ 2) * a ^ 2 ≤ a ^ 2 + m * (a * r + r * a) + (σ2 + m ^ 2) * (r * r) := by
  have hS : 0 < σ2 + m ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  nlinarith [sq_nonneg (m * a + (σ2 + m ^ 2) * r)]

/-- **Diagonal of the lift covariance** is at least `σ²/(σ²+m₃²)` on nondegenerate columns. -/
theorem liftCovG_diag_ge (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (s : ℝ)
    (hσ : 0 < (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (l : Fin (m + 1)) (hD : 0 < ∑ i, dev y i l ^ 2) :
    0 < liftCovG ν y s l l := by
  set m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set σ2 := (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - m3 ^ 2 with hσ2
  have e4 : (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 = σ2 + m3 ^ 2 := by rw [hσ2]; ring
  have hA : ∑ i, liftA y id l i ^ 2 = 1 := by
    unfold liftA; simp only [id, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hD.le, div_self hD.ne']
  unfold liftCovG liftCov
  rw [e4]
  have hS : 0 < σ2 / (σ2 + m3 ^ 2) := by positivity
  calc (0 : ℝ) < σ2 / (σ2 + m3 ^ 2) * ∑ i, liftA y id l i ^ 2 := by rw [hA]; linarith
    _ = ∑ i, σ2 / (σ2 + m3 ^ 2) * liftA y id l i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have := lift_diag_pt (liftA y id l i) (liftR y id s l i) m3 σ2 hσ
        simpa [sq] using this

/-- `hdiag` of `RetainedLinHypG` for any square factor of the lift covariance. -/
theorem hdiag_of_factor (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (s : ℝ)
    (hσ : 0 < (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA' : ∀ j l, ∑ a, A' j a * A' l a = liftCovG ν y s j l) (l : Fin (m + 1)) :
    ∑ a, A' l a ^ 2 ≠ 0 := by
  have := hA' l l
  simp only [← sq] at this
  rw [this]; exact (liftCovG_diag_ge ν y s hσ l (hD l)).ne'

/-- **`RetainedLinHypG` from data and [18, D.4].** -/
def RetainedLinHypG.ofBlock {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ}
    {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ}
    {κ K' c₀ Cb ε E ω : ℝ} (hD1 : BlockD4First κ K' Cb) (hD2 : BlockD4Second κ K' c₀ Cb)
    (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω)
    (hP : PopFactor κ K' A B₀ lam)
    (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hΔS : ∀ j ∈ c (resample x w), ∀ l ∈ c (resample x w), |liftDelta ν (resample x w) A s j l| ≤ ε)
    (hΔE : ∀ j l, |liftDelta ν (resample x w) A s j l| ≤ E)
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (hc : ((k + 1 : ℕ) : ℝ) ^ 2 * ε * (ω * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀)
    (L K R : ℝ) (hK : 0 ≤ K) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
      gt lam B₀ t ≤ R)
    (hC : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) s -
      innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| ≤ L * |s - t|)
    (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (h1 : |s + innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t /
      gt lam B₀ t - t| ≤ R)
    (h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
      κX κY κE κH (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
        (gt lam B₀ t)) w) - t| ≤ R) :
    RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH where
  A' := A'
  Δ := liftDelta ν (resample x w) A
  HJ := HJf lam (-(s • ones (m + 1))) B₀ (liftDelta ν (resample x w) A s)
  Q := blkT2 Cb A (liftDelta ν (resample x w) A s) s
  L := L
  K := K
  R := R
  Elift := liftErrC ν d (resample x w) s
  hl := hP.1
  hK := hK
  hn := hn
  hDv := hDv
  hs := hs
  hσ := hσ
  hA' := hA'
  hdiag := hdiag
  hlift := fun J _ _ => le_rfl
  hcov₀ := hP.2.1
  hQJ := (inner_block_fields hD1 hD2 hCb hε hεE hω ν (resample x w) s hs A A' B₀
    (liftDelta ν (resample x w) A s) lam hP hA' (fun _ _ => rfl) (c (resample x w)) k hΔS hΔE
    hW0 hW hc).1
  hQ0 := fun J => blkT2_nonneg hCb A _ s J
  hΔs := fun _ _ => rfl
  hΔt := fun _ _ => rfl
  hD := hD
  hf := hf
  hR := hR
  hC := hC
  hQ := hQ
  he := he
  h1 := h1
  h2 := h2

/-- The block error of `ofBlock` is explicit. -/
theorem RetainedLinHypG.ofBlock_blk {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ}
    {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ}
    {κ K' c₀ Cb ε E ω : ℝ} (hD1 : BlockD4First κ K' Cb) (hD2 : BlockD4Second κ K' c₀ Cb)
    (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω)
    (hP : PopFactor κ K' A B₀ lam)
    (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hΔS : ∀ j ∈ c (resample x w), ∀ l ∈ c (resample x w), |liftDelta ν (resample x w) A s j l| ≤ ε)
    (hΔE : ∀ j l, |liftDelta ν (resample x w) A s j l| ≤ E)
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (hc : ((k + 1 : ℕ) : ℝ) ^ 2 * ε * (ω * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀)
    (L K R : ℝ) (hK : 0 ≤ K) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
      gt lam B₀ t ≤ R)
    (hC : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) s -
      innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| ≤ L * |s - t|)
    (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (h1 : |s + innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t /
      gt lam B₀ t - t| ≤ R)
    (h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
      κX κY κE κH (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
        (gt lam B₀ t)) w) - t| ≤ R) :
    (RetainedLinHypG.ofBlock (d := d) (κX := κX) (κY := κY) (κE := κE) (κH := κH) hD1 hD2 hCb hε
      hεE hω hP A' hA' hdiag hΔS hΔE hW0 hW hc L K R hK hn hDv hs hσ hD hf hR hC hQ he h1 h2).blk ≤
      ε * ω * blockSum A s (8 * Cb) ((univ : Finset (Fin (m + 1))).powersetCard (k + 1)) +
        2 * (ω ^ 2 * ∑ j ∈ c (resample x w), ∑ l ∈ c (resample x w),
          liftDelta ν (resample x w) A s j l ^ 2 * pairW A s (16 * Cb) j l) +
        ε * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin (m + 1))).powerset.filter (fun J => k + 1 < J.card)) +
        E * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin (m + 1))).powerset.filter (fun J => ¬ J ⊆ c (resample x w))) :=
  (inner_block_fields hD1 hD2 hCb hε hεE hω ν (resample x w) s hs A A' B₀
    (liftDelta ν (resample x w) A s) lam hP hA' (fun _ _ => rfl) (c (resample x w)) k hΔS hΔE
    hW0 hW hc).2.2

/-- Population level sum through the block mgf. -/
theorem levelF_pop_le (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Finset (Fin (m + 1)))
    {K z η s : ℝ} (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hspec : ∀ u : Fin (m + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (Kp : 0 < K) (zp : 0 < z) (ep : 0 < η)
    (central : η ≤ (standardArray (m + 1)).real {g | ∀ j, correlatedObservation A g j ≤ s}) (i : ℕ) :
    levelF (fun J => maskMass (standardArray (m + 1)) S (correlatedObservation A) J s) i ≤
      mgfPrice K z η / z ^ i := by
  classical
  have hall := blockSum_all_le A hunit hspec Kp zp.le ep central
  have hzi : 0 < z ^ i := pow_pos zp i
  rw [le_div_iff₀ hzi]
  unfold levelF
  calc (∑ J ∈ (univ : Finset (Fin (m + 1))).powersetCard i,
        maskMass (standardArray (m + 1)) S (correlatedObservation A) J s) * z ^ i
      ≤ ∑ J ∈ (univ : Finset (Fin (m + 1))).powersetCard i, z ^ J.card * blockG A J s := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun J hJ => ?_
        rw [(Finset.mem_powersetCard.1 hJ).2, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hzi.le
        by_cases h : J ⊆ S
        · rw [maskMass_eq_blockG S A h]
        · unfold maskMass; rw [if_neg h]; exact blockG_nonneg A J s
    _ ≤ blockSum A s z (univ : Finset (Fin (m + 1))).powerset := by
        unfold blockSum
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun J hJ => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hJ).1)
          (fun J _ _ => mul_nonneg (pow_nonneg zp.le _) (blockG_nonneg A J s))
    _ ≤ mgfPrice K z η := hall

/-- **Population/sample factor swap in `exactRest`.** The rest error against the population factor
is at most the one against any factor plus the population top level. -/
theorem exactRest_swap {ν : ProbabilityMeasure ℝ} {d : ℕ} (y : Rows n (m + 1)) (s : ℝ)
    (S : Finset (Fin (m + 1))) (k : ℕ) (A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Elift : Finset (Fin (m + 1)) → ℝ) {K z η : ℝ} (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hspec : ∀ u : Fin (m + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (Kp : 0 < K) (zp : 0 < z) (ep : 0 < η)
    (central : η ≤ (standardArray (m + 1)).real {g | ∀ j, correlatedObservation A g j ≤ s}) :
    exactRest ν d y s S k A Elift ≤
      exactRest ν d y s S k A' Elift + 2 * (mgfPrice K z η / z ^ (k + 1)) := by
  have h1 := levelF_pop_le A S hunit hspec Kp zp ep central (k + 1)
  have h2 : 0 ≤ levelF (fun J => maskMass (standardArray (m + 1)) S (correlatedObservation A') J s)
      (k + 1) := by
    unfold levelF
    refine Finset.sum_nonneg fun J _ => ?_
    unfold maskMass; split_ifs
    · exact measureReal_nonneg
    · exact le_rfl
  unfold exactRest
  linarith

end Section811
end OrdinaryWildThreeHalves
