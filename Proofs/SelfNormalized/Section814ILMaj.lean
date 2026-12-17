/-
  GAP 6, part 10: the inner linearization width `ILsplit` bounded on good weights by explicit
  pieces: covariance squares, column sizes, centred row sums, deletion indicators, the
  lift-perturbation quadratic form (shared with `blockXD`), and deterministic data terms.
-/
import SelfNormalized.Section814CovLin2
import SelfNormalized.Section814BlockXD

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem decErr_le_powerset (S : Finset (Fin p)) (r : Finset (Fin p) → ℝ) (hr : ∀ J, 0 ≤ r J)
    (k : ℕ) : decErr S r k ≤ ∑ J ∈ (univ : Finset (Fin p)).powerset.filter (fun J => J ⊆ S), r J := by
  classical
  unfold decErr
  rw [← Finset.sum_biUnion (s := range (k + 2)) (t := fun i => (univ : Finset (Fin p)).powersetCard i)
    ((univ : Finset (Fin p)).pairwise_disjoint_powersetCard.set_pairwise _)]
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun J _ _ => by split_ifs; exacts [hr J, le_rfl]
  intro J hJ
  rw [Finset.mem_biUnion] at hJ
  obtain ⟨i, -, hi⟩ := hJ
  exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hi).1

/-- **Second-order block majorants summed over the kept sieve: the lift quadratic form.** -/
theorem decErr_blkT2_le (ν : ProbabilityMeasure ℝ) {Cb ω : ℝ} (hCb : 0 ≤ Cb) (hω : 0 ≤ ω)
    (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p) {s s₁ : ℝ} (hs1 : |s| ≤ s₁)
    (S T : Finset (Fin p)) (hST : S ⊆ T) (k : ℕ)
    (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card)) :
    decErr S (blkT2 Cb A (liftDelta ν y A s) s) k ≤
      ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T, qEntry ν y A s₁ j l * pairW A s (16 * Cb) j l := by
  have h16 : (0 : ℝ) ≤ 16 * Cb := by positivity
  refine (decErr_le_powerset S _ (fun J => blkT2_nonneg hCb A _ s J) k).trans ?_
  refine (sum_blkT2_le hCb hω A (liftDelta ν y A s) s S
    (fun J => by linarith [logW_ge_one A J s]) hW _ (fun J hJ => (Finset.mem_filter.mp hJ).2)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ω)
  have hnn : ∀ j l, 0 ≤ qEntry ν y A s₁ j l * pairW A s (16 * Cb) j l :=
    fun j l => mul_nonneg (qEntry_nonneg ν _ A s₁ j l) (pairW_nonneg A h16 j l)
  calc ∑ j ∈ S, ∑ l ∈ S, liftDelta ν y A s j l ^ 2 * pairW A s (16 * Cb) j l
      ≤ ∑ j ∈ S, ∑ l ∈ S, qEntry ν y A s₁ j l * pairW A s (16 * Cb) j l :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_right (liftDelta_sq_le ν y A hs1 j l) (pairW_nonneg A h16 j l)
    _ ≤ ∑ j ∈ S, ∑ l ∈ T, qEntry ν y A s₁ j l * pairW A s (16 * Cb) j l :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg hST
          fun l _ _ => hnn j l
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ =>
        Finset.sum_nonneg fun l _ => hnn j l

variable {m : ℕ}

/-- The explicit majorant of `g · ILsplit` on good weights. -/
def ILmajRaw (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1))
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (t : ℝ) (k : ℕ)
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg T : Finset (Fin (m + 1)))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (B Cb ω s₁ η ET HT μP : ℝ)
    (μb : Finset (Fin (m + 1)) → ℝ)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ) (w : Vec n) : ℝ :=
  (∑ j, ∑ l, |H j l| * w3Ent x w j l) / 2 +
    ((∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then
        covAρ ν x t B μP H j l * (ρcol x w j + ρcol x w l) +
          covAμ ν x t B μP H j l * (μcol x w j + μcol x w l) else 0) +
      |∑ i, covF ν x t H Reg i (w i)| + covCrude ν t H Reg) / 2 +
    2 * ET + 2 * HT +
    η / 2 * (ω ^ 2 * ∑ j ∈ T, ∑ l ∈ T, qEntry ν (resample x w) A s₁ j l * pairW A t (16 * Cb) j l) +
    (1 / (2 * η) + 1) * decErr T (highMaj ν Cb t B A x μb) k +
    (∑ j, colWeight T k (linKA ν t B x μb D3) j * ρcol x w j +
      ∑ j, colWeight T k (linKB ν t B x μb D3) j * μcol x w j) +
    ∑ d ∈ T, (if d ∉ c (resample x w) then 1 else 0) * delWeight T k (refMaj ν t B x D3) d +
    |∑ i, refRow ν t x D3 T k i (w i) - ∑ i, ∫ y, refRow ν t x D3 T k i y ∂(ν : Measure ℝ)|

theorem highMaj_nonneg (ν : ProbabilityMeasure ℝ) {Cb : ℝ} (hCb : 0 ≤ Cb) (s B : ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) (μb : Finset (Fin p) → ℝ) (J : Finset (Fin p)) :
    0 ≤ highMaj ν Cb s B A x μb J := by
  unfold highMaj
  have := logW_ge_one A J s
  have := blockG_nonneg A J s
  have := pow_nonneg hCb J.card
  have : 0 ≤ logW (blockG A J s) ^ 3 := by positivity
  positivity

/-- **`ILsplit` on good weights.** -/
theorem IL_le_maj {κ K c₀ Cb : ℝ} (ν : ProbabilityMeasure ℝ) (d : ℕ)
    (hDE : BlockD4Edge κ K c₀ Cb) (hDH : BlockD4High ν d κ K c₀ Cb) (hCb : 0 ≤ Cb)
    (A Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    (t : ℝ) (ht : 0 ≤ t) (x : Rows n (m + 1)) (B : ℝ) (hB : 0 ≤ B) (hn : 0 < n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (k : ℕ) (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Reg T : Finset (Fin (m + 1))) (μb : Finset (Fin (m + 1)) → ℝ) (hμb0 : ∀ J, 0 ≤ μb J)
    {μP ω s₁ η ET HT g : ℝ} (hη : 0 < η) (hg : 0 < g) (hω : 0 ≤ ω) (hs1 : |t| ≤ s₁)
    (hW : ∀ J, logW (blockG A J t) ≤ ω * (1 + J.card))
    (hζT : ∀ J, J ⊆ T → J.card ≤ k + 1 → ∀ i, ζB B x J i ≤ 1) :
    ∃ D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ,
      (∀ J, (∑ ι, |D3 J ι|) ≤ Cb ^ J.card * logW (blockG A J t) *
          Real.sqrt (logW (blockG A J t)) * blockG A J t) ∧
      ∀ w : Vec n,
        (∀ i, |w i| ≤ B) → c (resample x w) ⊆ T →
        (∀ j ∈ T, 0 < ∑ k, dev x k j ^ 2) →
        (∀ j ∈ T, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2) →
        (∀ J, J ⊆ c (resample x w) → J.card ≤ k + 1 →
          blockDev A J (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) t))
            (gvB ν (liftR (resample x w) (enumJ J) t)) * logW (blockG A J t) ≤ c₀ ∧
          cubMass (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) t))
            (gvB ν (liftR (resample x w) (enumJ J) t)) (edgeκ ν) * logW (blockG A J t) *
            Real.sqrt (logW (blockG A J t)) ≤ c₀ ∧
          μJ x w J ≤ μb J ∧ ∀ i, ζB B x J i + μb J ≤ 1) →
        (∀ j, 0 < Q0 x j j) → (∀ j, |eW x w j j| ≤ 1 / 2) →
        (∀ j, linW (colA x j) w ^ 2 ≤ n / 4) →
        (∀ j ∈ Reg, 0 < ∑ k, dev x k j ^ 2) →
        (∀ j ∈ Reg, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2) →
        (∀ j ∈ Reg, ∀ l ∈ Reg, μcol x w j + μcol x w l ≤ μP) →
        edgeTail ν (resample x w) t (c (resample x w)) k ≤ ET →
        highTail ν d (resample x w) t (c (resample x w)) k ≤ HT →
        g * ILsplit ν d x c t k H (covKX ν x t Reg) (covKY ν x t Reg)
            (∑ i, ∫ y, refRow ν t x D3 T k i y ∂(ν : Measure ℝ)) 0 g w ≤
          ILmajRaw ν x c t k H Reg T A B Cb ω s₁ η ET HT μP μb D3 w := by
  obtain ⟨D3, hD3, hEW⟩ := edge_width (n := n) hDE ν A Bm lam hP t ht x B hn
  refine ⟨D3, hD3, fun w hw hST hDx hgx hJ hQ0 he hL hDR hgR hμR hET hHT => ?_⟩
  set y := resample x w
  set S := c y
  set κE := ∑ i, ∫ y, refRow ν t x D3 T k i y ∂(ν : Measure ℝ)
  -- edge sieve
  have hE := hEW w S T k κE μb hST hw hDx hgx fun J hJS hc =>
    ⟨(hJ J hJS hc).1, (hJ J hJS hc).2.2.1, (hJ J hJS hc).2.2.2⟩
  have hGood : ∀ J, J ⊆ S → J.card ≤ k + 1 → BlockGood x w B J (μb J) := fun J hJS hc =>
    ⟨hw, fun j hj => hDx j (hST (hJS hj)), fun j hj => hgx j (hST (hJS hj)),
      (hJ J hJS hc).2.2.1, (hJ J hJS hc).2.2.2⟩
  -- remainder split
  have hR1 : decErr S (edgeRem ν Cb A y t) k ≤
      η / 2 * decErr S (blkT2 Cb A (liftDelta ν y A t) t) k +
        1 / (2 * η) * decErr S (highRem ν Cb A y t) k := by
    have := decErr_le_of S (edgeRem ν Cb A y t) (fun J => η / 2 * blkT2 Cb A (liftDelta ν y A t) t J +
      1 / (2 * η) * highRem ν Cb A y t J) k fun J _ _ => edgeRem_le ν hCb A y t J hσ hη
    rw [decErr_add] at this
    have e1 : decErr S (fun J => η / 2 * blkT2 Cb A (liftDelta ν y A t) t J) k =
        η / 2 * decErr S (blkT2 Cb A (liftDelta ν y A t) t) k := by
      unfold decErr; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun J _ => ?_; split_ifs <;> simp
    have e2 : decErr S (fun J => 1 / (2 * η) * highRem ν Cb A y t J) k =
        1 / (2 * η) * decErr S (highRem ν Cb A y t) k := by
      unfold decErr; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun J _ => ?_; split_ifs <;> simp
    linarith
  have hQF := decErr_blkT2_le ν hCb hω A y hs1 S T hST k hW
  have hHi : decErr S (highRem ν Cb A y t) k ≤ decErr T (highMaj ν Cb t B A x μb) k :=
    (decErr_le_of S _ _ k fun J hJS hc => highRem_le_det ν hCb A x w t B J μb hn (hGood J hJS hc)).trans
      (decErr_mono S T hST _ (highMaj_nonneg ν hCb t B A x μb) k)
  have hHi0 : 0 ≤ decErr T (highMaj ν Cb t B A x μb) k :=
    sum_nonneg fun _ _ => sum_nonneg fun J _ => by
      split_ifs; exacts [highMaj_nonneg ν hCb t B A x μb J, le_rfl]
  -- linearization
  have hLin : decErr S (linRem ν t B x μb D3 w) k ≤
      ∑ j, colWeight T k (linKA ν t B x μb D3) j * ρcol x w j +
        ∑ j, colWeight T k (linKB ν t B x μb D3) j * μcol x w j := by
    rw [← linRem_col]
    refine decErr_mono S T hST _ (fun J => ?_) k
    obtain ⟨hA, hB'⟩ := linK_nonneg ν t B hB x μb hμb0 D3 J
    unfold linRem
    have h1 : 0 ≤ ρJ x w J := ρJ_nonneg x w J
    have h2 : 0 ≤ μJ x w J := μJ_nonneg x w J
    unfold linKA at hA; unfold linKB at hB'
    have := mul_nonneg hA h1
    have := mul_nonneg hB' h2
    nlinarith
  -- deleted blocks
  have hDel : delSieve S T (refCub ν t x D3 w) k ≤
      ∑ d ∈ T, (if d ∉ S then 1 else 0) * delWeight T k (refMaj ν t B x D3) d :=
    delSieve_le_ind S T k _ _ fun J hJT hc => refCub_abs_le ν t B x D3 w J hw hB (hζT J hJT hc)
  -- high sieve
  have hHigh : |corrSum S (highCJ ν d y t) k - 0| ≤ decErr S (highRem ν Cb A y t) k := by
    rw [sub_zero]
    exact high_sieve_le ν d hDH A Bm lam hP t ht y S k fun J hJS hc =>
      ⟨(hJ J hJS hc).1, (hJ J hJS hc).2.1⟩
  -- covariance
  have hcov2 := covLin2_le ν x w t B μP H Reg hn hw hDR hgR hμR
  -- centred reference
  have hRef : |corrSum T (refCub ν t x D3 w) k - κE| =
      |∑ i, refRow ν t x D3 T k i (w i) - κE| := by rw [refCub_row]
  have hcov : |(∑ j, ∑ l, H j l * ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      (liftX (resample x w) t j l - covKX ν x t Reg j l) +
      ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (liftY (resample x w) t j l - covKY ν x t Reg j l))) / 2| ≤
      ((∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then
        covAρ ν x t B μP H j l * (ρcol x w j + ρcol x w l) +
          covAμ ν x t B μP H j l * (μcol x w j + μcol x w l) else 0) +
      |∑ i, covF ν x t H Reg i (w i)| + covCrude ν t H Reg) / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right hcov2 (by norm_num)
  have hIL : g * ILsplit ν d x c t k H (covKX ν x t Reg) (covKY ν x t Reg) κE 0 g w =
      covLin ν x t H (covKX ν x t Reg) (covKY ν x t Reg) w + 2 * edgeTail ν y t S k +
        |corrSum S (edgeCJ ν y t) k - κE| +
        (2 * highTail ν d y t S k + |corrSum S (highCJ ν d y t) k - 0|) := by
    unfold ILsplit; field_simp; rfl
  rw [hIL]
  unfold covLin ILmajRaw
  have hη2 : 0 ≤ η / 2 := by positivity
  have hQF2 := mul_le_mul_of_nonneg_left hQF hη2
  have hBl := mul_nonneg hη2 (sq_nonneg ω)
  have hηi : 0 ≤ 1 / (2 * η) := by positivity
  have hHi2 := mul_le_mul_of_nonneg_left hHi hηi
  rw [hRef] at hE
  linarith

end Section811
end OrdinaryWildThreeHalves
