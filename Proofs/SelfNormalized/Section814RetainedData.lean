/-
  The data conjunct of `RetainedFactoryG` for the blockwise inner hypotheses `ofBlock`:
  deterministic part `Pe` (strip-free sieve rest with the sample factor, population top level,
  negligible high-level block sums) and mean-channel part (`blockXD` + the double-deletion
  function), uniformly over the levels `s ∈ [s₀, s₁]`.
-/
import SelfNormalized.Section814QMean
import SelfNormalized.Section814DoubleDel

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

theorem extraDel_anti {p : ℕ} (ν : ProbabilityMeasure ℝ) (c₀ : ℝ) (c : Rows n p → Finset (Fin p))
    (y : Rows n p) {s₀ s : ℝ} (h : s₀ ≤ s) : extraDel ν c₀ c y s ≤ extraDel ν c₀ c y s₀ :=
  Finset.sum_le_sum fun j _ => measureReal_mono (fun w hw => h.trans_lt hw)

/-- **Data conjunct for the blockwise inner hypotheses.** -/
theorem ofBlock_data_le {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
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
        (gt lam B₀ t)) w) - t| ≤ R)
    -- level window, kept superset, population count mgf
    {s₀ s₁ : ℝ} (h0 : s₀ ≤ s) (h1' : s ≤ s₁) (T : Finset (Fin (m + 1)))
    (hT : c (resample x w) ⊆ T) {Kq z η : ℝ} (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hspec : ∀ u : Fin (m + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (Kp : 0 < Kq) (zp : 0 < z) (hz : 8 * Cb ≤ z) (ep : 0 < η)
    (central : η ≤ (standardArray (m + 1)).real {g | ∀ j, correlatedObservation A g j ≤ s₀})
    -- strip-free rest with the sample factor, and the extra deletions
    {Prest : ℝ} (hrest : exactRest ν d (resample x w) s (c (resample x w)) k A'
      (liftErrC ν d (resample x w) s) ≤ Prest)
    (c₀' : ℝ) {Xe : ℝ} (hext : extraDel ν c₀' c (resample x w) s₀ ≤ Xe) :
    let H := RetainedLinHypG.ofBlock (d := d) (κX := κX) (κY := κY) (κE := κE) (κH := κH) hD1 hD2
      hCb hε hεE hω hP A' hA' hdiag hΔS hΔE hW0 hW hc L K R hK hn hDv hs hσ hD hf hR hC hQ he h1 h2
    exactRest ν d (resample x w) s (c (resample x w)) k A H.Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) + H.blk +
        extraDel ν c₀' c (resample x w) s ≤
      (Prest + 2 * (mgfPrice Kq z η / z ^ (k + 1)) +
          ε * ω * (2 * ((8 * Cb / z) ^ (k + 1) * mgfPrice Kq z η))) +
        (blockXD ν x c A T s₀ s₁ E ω Cb w + Xe) := by
  intro H
  haveI : IsProbabilityMeasure (standardArray (m + 1)) := Measure.pi.instIsProbabilityMeasure _
  have hblk := RetainedLinHypG.ofBlock_blk (d := d) (κX := κX) (κY := κY) (κE := κE) (κH := κH)
    hD1 hD2 hCb hε hεE hω hP A' hA' hdiag hΔS hΔE hW0 hW hc L K R hK hn hDv hs hσ hD hf hR hC hQ
    he h1 h2
  have hswap := exactRest_swap (ν := ν) (d := d) (resample x w) s (c (resample x w)) k A A'
    (liftErrC ν d (resample x w) s) hunit hspec Kp zp ep
    (central.trans (measureReal_mono fun g hg j => (hg j).trans h0))
  have hX := blockXD_ge ν x c A T (s₀ := s₀) (s₁ := s₁) (E := E) (ω := ω) (Cb := Cb) w hT hω hCb
    h0 (by rw [abs_of_nonneg hs]; exact h1') le_rfl (hε.trans hεE)
  have hTop := blockTop_le A hunit hspec Kp hCb zp hz ep central h0 k
  have hTop' := mul_le_mul_of_nonneg_left hTop (mul_nonneg hε hω)
  have hext' := (extraDel_anti ν c₀' c (resample x w) h0).trans hext
  have eE : H.Elift = liftErrC ν d (resample x w) s := rfl
  rw [eE]
  have e1 : ε * ω * (blockSum A s (8 * Cb) ((univ : Finset (Fin (m + 1))).powersetCard (k + 1)) +
      blockSum A s (8 * Cb) ((univ : Finset (Fin (m + 1))).powerset.filter
        (fun J => k + 1 < J.card))) =
      ε * ω * blockSum A s (8 * Cb) ((univ : Finset (Fin (m + 1))).powersetCard (k + 1)) +
      ε * ω * blockSum A s (8 * Cb) ((univ : Finset (Fin (m + 1))).powerset.filter
        (fun J => k + 1 < J.card)) := by ring
  rw [e1] at hTop'
  have hb : H.blk ≤ _ := hblk
  linarith

/-- The uniform block log-weight constant on levels `0 ≤ s ≤ s₁`. -/
def omegaW (κ K s₁ : ℝ) : ℝ :=
  1 + (s₁ + 1) ^ 2 / (2 * κ) + |Real.log (Real.sqrt (π / ((1 / K) / 2)))|

/-- The global entry bound of the lift perturbation on levels `|s| ≤ s₁`. -/
def EW (ν : ProbabilityMeasure ℝ) (s₁ : ℝ) : ℝ :=
  2 + (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * s₁ + |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s₁ ^ 2 / 4))

/-- The kept-entry bound of the lift perturbation on levels `|s| ≤ s₁`. -/
def epsW (ν : ProbabilityMeasure ℝ) (εc s₁ M₁ : ℝ) : ℝ :=
  εc + (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * s₁ * Real.sqrt M₁ +
    |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s₁ ^ 2 * M₁ / 4))

/-- **Block inputs of `ofBlock` on good data and multipliers**, uniformly in `0 ≤ s ≤ s₁`. -/
theorem block_inputs {P : ProbabilityMeasure (Vec (m + 1))} {M κ K : ℝ} (data : dataClass P M κ K)
    (kp : 0 < κ) (Kp : 0 < K) (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1) (S : Finset (Fin (m + 1)))
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) {εc M₁ s s₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M₁)
    (hcorr : ∀ j ∈ S, ∀ l ∈ S, |corrS y j l - ∑ a, A j a * A l a| ≤ εc)
    (hs : 0 ≤ s) (hs₁ : s ≤ s₁) :
    (∀ j ∈ S, ∀ l ∈ S, |liftDelta ν y A s j l| ≤ epsW ν εc s₁ M₁) ∧
    (∀ j l, |liftDelta ν y A s j l| ≤ EW ν s₁) ∧
    (∀ J, 0 ≤ logW (blockG A J s)) ∧
    (∀ J, logW (blockG A J s) ≤ omegaW κ K s₁ * (1 + J.card)) := by
  have hss : |s| ≤ s₁ := by rw [abs_of_nonneg hs]; exact hs₁
  have h3 : |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s| ≤ |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * s₁ :=
    mul_le_mul_of_nonneg_left hss (abs_nonneg _)
  have hs2 : s ^ 2 ≤ s₁ ^ 2 := pow_le_pow_left₀ hs hs₁ 2
  refine ⟨fun j hj l hl => ?_, fun j l => ?_, fun J => ?_, fun J => ?_⟩
  · have h := liftDelta_kept ν y s A S hM₁ hM hD hcorr j hj l hl
    have h4 : |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 * M₁ / 4) ≤
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s₁ ^ 2 * M₁ / 4) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_right hs2 hM₁; linarith
    have h3' := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg M₁)
    unfold liftDelta epsW; linarith
  · have h := liftDelta_global ν y s A hunit hD j l
    have h4 : |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s ^ 2 / 4) ≤
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (s₁ ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
    unfold liftDelta EW; linarith
  · exact (logW_blockG_le data kp Kp A fac J hs).2.1
  · have h := (logW_blockG_le data kp Kp A fac J hs).2.2
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold omegaW
    have : (s + 1) ^ 2 ≤ (s₁ + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * κ)
    linarith

end Section811
end OrdinaryWildThreeHalves
