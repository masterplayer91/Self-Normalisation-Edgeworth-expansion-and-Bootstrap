/-
  GAP 6, part 2: the cubic and higher-order Edgeworth corrections of a block, compared with
  population Gaussian derivatives. NAMED INPUTS (cited [18, Lemma D.4] together with the Hermite
  integration-by-parts representation of the Edgeworth correction; reported to Debraj):

  * `BlockD4Edge`: for a block `J` of the population Gaussian (`κ I ⪯ AAᵀ ⪯ K I`) at level `s`
    there is a third-derivative tensor `D3` (of `G_J`) with `Σ|D3| ≤ Cb^{|J|} logW^{3/2} G_J`
    such that for every row-coefficient system `(a, b)` (any number of rows) whose block
    covariance is close to the population block,
      `|edgeCorr a b κ' s − cubLin a b κ' D3| ≤ Cb^{|J|} cubMass · ‖Σ(a,b) − R_J‖₁ · logW^{5/2} G_J`.
    (Paper §8.10: the cubic correction is `S_t(ν)`, a Gaussian third-derivative contraction; the
    covariance change costs two more derivatives.)
  * `BlockD4High`: the order-`d` higher Edgeworth corrections of a block are at most
    `Cb^{|J|} cubMass² logW³ G_J` (each further row factor is a third-derivative contraction).
-/
import SelfNormalized.Section814BlockD4
import SelfNormalized.Section814ILSplit

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- Contraction of the row cubic forms `Σᵢ Σₑ κₑ aᵢ^{⊗e} ⊗ bᵢ^{⊗(3−e)}` against a 3-tensor. -/
def cubLin {n k : ℕ} (a b : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ) (D3 : (Fin 3 → Fin k) → ℝ) : ℝ :=
  ∑ i, ∑ e : Fin 4, κ' e * ∑ ι : Fin 3 → Fin k,
    (∏ q : Fin 3, if (q : ℕ) < (e : ℕ) then a i (ι q) else b i (ι q)) * D3 ι

/-- `ℓ¹` mass of the row cubic forms. -/
def cubMass {n k : ℕ} (a b : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ) : ℝ :=
  (∑ e : Fin 4, |κ' e|) * ∑ i, (∑ j, (|a i j| + |b i j|)) ^ 3

theorem cubMass_nonneg {n k : ℕ} (a b : Fin n → Fin k → ℝ) (κ' : Fin 4 → ℝ) :
    0 ≤ cubMass a b κ' := by
  unfold cubMass
  exact mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => pow_nonneg (sum_nonneg fun _ _ => by positivity) _)

/-- Block covariance of a row-coefficient system. -/
def arrCov {n k : ℕ} (a b : Fin n → Fin k → ℝ) (j l : Fin k) : ℝ :=
  ∑ i, (a i j * a i l + b i j * b i l)

variable {p : ℕ}

/-- Block `ℓ¹` distance of the row covariance of a block system to the population block. -/
def blockDev {n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (a b : Fin n → Fin J.card → ℝ) : ℝ :=
  ∑ j, ∑ l, |arrCov a b j l - ∑ q, A (enumJ J j) q * A (enumJ J l) q|

theorem blockDev_nonneg {n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (a b : Fin n → Fin J.card → ℝ) : 0 ≤ blockDev A J a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- **Named input ([18, Lemma D.4] + Hermite representation): cubic correction of a block.** -/
def BlockD4Edge (κ K c₀ Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s : ℝ), 0 ≤ s → ∃ D3 : (Fin 3 → Fin J.card) → ℝ,
      (∑ ι, |D3 ι|) ≤ Cb ^ J.card * logW (blockG A J s) * Real.sqrt (logW (blockG A J s)) *
          blockG A J s ∧
      ∀ (n : ℕ) (a b : Fin n → Fin J.card → ℝ) (κ' : Fin 4 → ℝ),
        blockDev A J a b * logW (blockG A J s) ≤ c₀ →
        |edgeCorr a b κ' (fun _ => s) - cubLin a b κ' D3| ≤
          Cb ^ J.card * cubMass a b κ' * blockDev A J a b * logW (blockG A J s) ^ 2 *
            Real.sqrt (logW (blockG A J s)) * blockG A J s

/-- The row-coefficient system `(a, b)` of the Gaussian lift `gaussVec ν A R`. -/
def gvA (ν : ProbabilityMeasure ℝ) {k n : ℕ} (Ar Rr : Fin k → Vec n) : Fin n → Fin k → ℝ :=
  fun i j => Ar j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * Rr j i

def gvB (ν : ProbabilityMeasure ℝ) {k n : ℕ} (Rr : Fin k → Vec n) : Fin n → Fin k → ℝ :=
  fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) *
    Rr j i

/-- **Named input ([18, Lemma D.4] + Hermite representation): higher-order corrections.** -/
def BlockD4High (ν : ProbabilityMeasure ℝ) (d : ℕ) (κ K c₀ Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s : ℝ), 0 ≤ s →
      ∀ (n : ℕ) (Ar Rr : Fin J.card → Vec n),
        blockDev A J (gvA ν Ar Rr) (gvB ν Rr) * logW (blockG A J s) ≤ c₀ →
        cubMass (gvA ν Ar Rr) (gvB ν Rr) (edgeκ ν) * logW (blockG A J s) *
            Real.sqrt (logW (blockG A J s)) ≤ c₀ →
        |highCorr ν d Ar Rr (fun _ => s)| ≤
          Cb ^ J.card * cubMass (gvA ν Ar Rr) (gvB ν Rr) (edgeκ ν) ^ 2 *
            logW (blockG A J s) ^ 3 * blockG A J s

variable {n : ℕ}

theorem edgeCJ_eq_gv (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) :
    edgeCJ ν y s J = edgeCorr (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
      (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) (fun _ => s) := rfl

/-- Per-block cubic remainder majorant. -/
def edgeRem (ν : ProbabilityMeasure ℝ) (Cb : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p)
    (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * cubMass (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
      (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) *
    blockDev A J (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) (gvB ν (liftR y (enumJ J) s)) *
    logW (blockG A J s) ^ 2 * Real.sqrt (logW (blockG A J s)) * blockG A J s

/-- Per-block higher-order majorant. -/
def highRem (ν : ProbabilityMeasure ℝ) (Cb : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p)
    (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * cubMass (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
      (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) ^ 2 * logW (blockG A J s) ^ 3 * blockG A J s

/-- Sieve sums differ by at most the summed absolute differences on the kept blocks. -/
theorem corrSum_sub_le (S : Finset (Fin p)) (C C' : Finset (Fin p) → ℝ) (k : ℕ) :
    |corrSum S C k - corrSum S C' k| ≤ decErr S (fun J => |C J - C' J|) k := by
  unfold corrSum decErr
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
  split_ifs <;> simp

theorem corrSum_abs_le (S : Finset (Fin p)) (C : Finset (Fin p) → ℝ) (k : ℕ) :
    |corrSum S C k| ≤ decErr S (fun J => |C J|) k := by
  have h := corrSum_sub_le S C (fun _ => 0) k
  have h0 : corrSum S (fun _ => (0 : ℝ)) k = 0 := by unfold corrSum; simp
  simpa [h0] using h

/-- **Cubic corrections of the kept sieve = population third-derivative contractions.** -/
theorem edge_sieve_lin {κ K c₀ Cb : ℝ} (hD : BlockD4Edge κ K c₀ Cb)
    (ν : ProbabilityMeasure ℝ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (hP : PopFactor κ K A Bm lam) (s : ℝ) (hs : 0 ≤ s) :
    ∃ D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ,
      (∀ J, (∑ ι, |D3 J ι|) ≤ Cb ^ J.card * logW (blockG A J s) *
          Real.sqrt (logW (blockG A J s)) * blockG A J s) ∧
      ∀ (y : Rows n p) (S : Finset (Fin p)) (k : ℕ),
        (∀ J, J ⊆ S → J.card ≤ k + 1 →
          blockDev A J (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
            (gvB ν (liftR y (enumJ J) s)) * logW (blockG A J s) ≤ c₀) →
        |corrSum S (edgeCJ ν y s) k -
            corrSum S (fun J => cubLin (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
              (gvB ν (liftR y (enumJ J) s)) (edgeκ ν) (D3 J)) k| ≤
          decErr S (edgeRem ν Cb A y s) k := by
  choose D3 hD3 hcmp using fun J : Finset (Fin p) => hD p A Bm lam hP J s hs
  refine ⟨D3, hD3, fun y S k hsm => ?_⟩
  refine (corrSum_sub_le S _ _ k).trans ?_
  unfold decErr
  refine sum_le_sum fun i hi => sum_le_sum fun J hJ => ?_
  split_ifs with hJS
  · have hc : J.card ≤ k + 1 := by
      rw [mem_powersetCard] at hJ; rw [hJ.2]; rw [Finset.mem_range] at hi; omega
    show |edgeCJ ν y s J - _| ≤ _
    rw [edgeCJ_eq_gv]
    exact hcmp J n _ _ (edgeκ ν) (hsm J hJS hc)
  · exact le_rfl

theorem highCJ_eq_corr (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (J : Finset (Fin p)) :
    highCJ ν d y s J = highCorr ν d (liftA y (enumJ J)) (liftR y (enumJ J) s) (fun _ => s) := rfl

/-- **Higher-order corrections of the kept sieve.** -/
theorem high_sieve_le {κ K c₀ Cb : ℝ} (ν : ProbabilityMeasure ℝ) (d : ℕ)
    (hD : BlockD4High ν d κ K c₀ Cb)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam) (s : ℝ)
    (hs : 0 ≤ s) (y : Rows n p) (S : Finset (Fin p)) (k : ℕ)
    (hsm : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      blockDev A J (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s))
          (gvB ν (liftR y (enumJ J) s)) * logW (blockG A J s) ≤ c₀ ∧
      cubMass (gvA ν (liftA y (enumJ J)) (liftR y (enumJ J) s)) (gvB ν (liftR y (enumJ J) s))
          (edgeκ ν) * logW (blockG A J s) * Real.sqrt (logW (blockG A J s)) ≤ c₀) :
    |corrSum S (highCJ ν d y s) k| ≤ decErr S (highRem ν Cb A y s) k := by
  refine (corrSum_abs_le S _ k).trans ?_
  unfold decErr
  refine sum_le_sum fun i hi => sum_le_sum fun J hJ => ?_
  split_ifs with hJS
  · have hc : J.card ≤ k + 1 := by
      rw [mem_powersetCard] at hJ; rw [hJ.2]; rw [Finset.mem_range] at hi; omega
    show |highCJ ν d y s J| ≤ _
    rw [highCJ_eq_corr]
    exact hD p A Bm lam hP J s hs n _ _ (hsm J hJS hc).1 (hsm J hJS hc).2
  · exact le_rfl

end Section811
end OrdinaryWildThreeHalves
