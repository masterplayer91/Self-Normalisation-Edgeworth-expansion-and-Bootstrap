/-
  GAP 6, part 4: the cubic sieve sum of the inner width. On good weights,
  `|corrSum S edgeCJ − κE|` is at most
  * the [18, D.4] comparison remainders `decErr S edgeRem` (population third derivatives),
  * the weight linearization `decErr S (K_J (A_J ρJ + B_J μJ))`,
  * the deleted blocks `delSieve S T` of the reference row sums, and
  * `|corrSum T (cubLin ref) − κE|`, a centred row sum in the weights.
-/
import SelfNormalized.Section814NormLin

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Sieve mass of blocks meeting a deleted column (each block once per deleted column). -/
def delSieve (S T : Finset (Fin p)) (C : Finset (Fin p) → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
    ∑ d ∈ T, if d ∉ S ∧ J ⊆ T ∧ d ∈ J then |C J| else 0

theorem corrSum_super (S T : Finset (Fin p)) (hST : S ⊆ T) (C : Finset (Fin p) → ℝ) (k : ℕ) :
    |corrSum S C k - corrSum T C k| ≤ delSieve S T C k := by
  classical
  unfold corrSum delSieve
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
  by_cases hS : J ⊆ S
  · rw [if_pos hS, if_pos (hS.trans hST), sub_self, abs_zero]
    exact sum_nonneg fun _ _ => by split_ifs <;> simp
  · rw [if_neg hS, zero_sub, abs_neg]
    by_cases hT : J ⊆ T
    · rw [if_pos hT]
      obtain ⟨d, hdJ, hdS⟩ := Finset.not_subset.mp hS
      have hdT : d ∈ T := hT hdJ
      calc |C J| = if d ∉ S ∧ J ⊆ T ∧ d ∈ J then |C J| else 0 := by
            rw [if_pos ⟨hdS, hT, hdJ⟩]
        _ ≤ _ := single_le_sum (f := fun d => if d ∉ S ∧ J ⊆ T ∧ d ∈ J then |C J| else 0)
            (fun _ _ => by dsimp only; split_ifs <;> simp) hdT
    · rw [if_neg hT, abs_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> simp

theorem decErr_mono (S T : Finset (Fin p)) (hST : S ⊆ T) (r : Finset (Fin p) → ℝ)
    (hr : ∀ J, 0 ≤ r J) (k : ℕ) : decErr S r k ≤ decErr T r k := by
  unfold decErr
  refine sum_le_sum fun i _ => sum_le_sum fun J _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hST) h2
  · exact hr J
  · exact le_rfl

theorem decErr_le_of (S : Finset (Fin p)) (r r' : Finset (Fin p) → ℝ) (k : ℕ)
    (h : ∀ J, J ⊆ S → J.card ≤ k + 1 → r J ≤ r' J) : decErr S r k ≤ decErr S r' k := by
  unfold decErr
  refine sum_le_sum fun i hi => sum_le_sum fun J hJ => ?_
  split_ifs with hS
  · refine h J hS ?_
    rw [mem_powersetCard] at hJ; rw [hJ.2]; rw [Finset.mem_range] at hi; omega
  · exact le_rfl

/-- Size of a cubic contraction. -/
theorem cubLin_abs_le {n k : ℕ} (a b : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ)
    (D3 : (Fin 3 → Fin k) → ℝ) (M : Fin n → ℝ)
    (hM : ∀ i j, |a i j| ≤ M i ∧ |b i j| ≤ M i) :
    |cubLin a b κ' D3| ≤ (∑ e : Fin 4, |κ' e|) * (∑ ι, |D3 ι|) * ∑ i, 3 * M i ^ 3 := by
  have h := cubLin_sub_le a b (fun _ _ => 0) (fun _ _ => 0) κ' D3 (fun i => M i)
    (fun i => M i)
    (fun i j => ⟨(hM i j).1, (hM i j).2, by simpa using (abs_nonneg _).trans (hM i j).1,
      by simpa using (abs_nonneg _).trans (hM i j).1⟩)
    (fun i j => ⟨by simpa using (hM i j).1, by simpa using (hM i j).2⟩)
  have h0 : cubLin (n := n) (k := k) (fun _ _ => 0) (fun _ _ => 0) κ' D3 = 0 := by
    unfold cubLin
    refine sum_eq_zero fun i _ => sum_eq_zero fun e _ => ?_
    rw [mul_eq_zero]; right
    refine sum_eq_zero fun ι _ => ?_
    rw [mul_eq_zero]; left
    exact prod_eq_zero (mem_univ (0 : Fin 3)) (by split_ifs <;> rfl)
  rw [h0, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun i _ => by ring

/-- The weight-linearization majorant of a block. -/
def linRem (ν : ProbabilityMeasure ℝ) (s B : ℝ) (x : Rows n p) (μb : Finset (Fin p) → ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (w : Vec n) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |edgeκ ν e|) * (∑ ι, |D3 J ι|) *
    (linAJ ν s B x J (μb J) * ρJ x w J + linBJ ν s B x J (μb J) * μJ x w J)

/-- The reference cubic row sum of a block. -/
def refCub (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows n p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (w : Vec n) (J : Finset (Fin p)) : ℝ :=
  cubLin (refA ν x J s w) (refB ν x J s w) (edgeκ ν) (D3 J)

/-- **The cubic sieve width.** -/
theorem edge_width {κ K c₀ Cb : ℝ} (hD : BlockD4Edge κ K c₀ Cb)
    (ν : ProbabilityMeasure ℝ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (hP : PopFactor κ K A Bm lam) (s : ℝ) (hs : 0 ≤ s) (x : Rows n p) (B : ℝ) (hn : 0 < n) :
    ∃ D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ,
      (∀ J, (∑ ι, |D3 J ι|) ≤ Cb ^ J.card * logW (blockG A J s) *
          Real.sqrt (logW (blockG A J s)) * blockG A J s) ∧
      ∀ (w : Vec n) (S T : Finset (Fin p)) (k : ℕ) (κE : ℝ) (μb : Finset (Fin p) → ℝ),
        S ⊆ T → (∀ i, |w i| ≤ B) →
        (∀ j ∈ T, 0 < ∑ k, dev x k j ^ 2) →
        (∀ j ∈ T, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2) →
        (∀ J, J ⊆ S → J.card ≤ k + 1 →
          blockDev A J (gvA ν (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s))
            (gvB ν (liftR (resample x w) (enumJ J) s)) * logW (blockG A J s) ≤ c₀ ∧
          μJ x w J ≤ μb J ∧ ∀ i, ζB B x J i + μb J ≤ 1) →
        |corrSum S (edgeCJ ν (resample x w) s) k - κE| ≤
          decErr S (edgeRem ν Cb A (resample x w) s) k +
            decErr S (linRem ν s B x μb D3 w) k +
            delSieve S T (refCub ν s x D3 w) k +
            |corrSum T (refCub ν s x D3 w) k - κE| := by
  obtain ⟨D3, hD3, hcmp⟩ := edge_sieve_lin (n := n) hD ν A Bm lam hP s hs
  refine ⟨D3, hD3, fun w S T k κE μb hST hw hDx hg hJ => ?_⟩
  set y := resample x w
  have h1 := hcmp y S k fun J hJS hc => (hJ J hJS hc).1
  have h2 : |corrSum S (fun J => cubLin (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
        (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) (D3 J)) k - corrSum S (refCub ν s x D3 w) k| ≤
      decErr S (linRem ν s B x μb D3 w) k := by
    refine (corrSum_sub_le S _ _ k).trans (decErr_le_of S _ _ k fun J hJS hc => ?_)
    have hJT : J ⊆ T := hJS.trans hST
    exact cubLin_lin2 ν x w s B J (edgeκ ν) (D3 J) hn (fun j hj => hDx j (hJT hj))
      (fun j hj => hg j (hJT hj)) hw (hJ J hJS hc).2.1 (hJ J hJS hc).2.2
  have h3 := corrSum_super S T hST (refCub ν s x D3 w) k
  calc |corrSum S (edgeCJ ν y s) k - κE|
      = |(corrSum S (edgeCJ ν y s) k - corrSum S (fun J => cubLin (gvA ν (liftA y (enumJ J))
            (liftR y (enumJ J) s)) (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) (D3 J)) k) +
          (corrSum S (fun J => cubLin (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
            (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) (D3 J)) k - corrSum S (refCub ν s x D3 w) k) +
          (corrSum S (refCub ν s x D3 w) k - corrSum T (refCub ν s x D3 w) k) +
          (corrSum T (refCub ν s x D3 w) k - κE)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add
        ((abs_add _ _).trans (add_le_add h1 h2)) h3)) le_rfl)

end Section811
end OrdinaryWildThreeHalves
