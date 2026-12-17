/-
  The Gaussian derivative estimate of [18, Lemma D.4] on small blocks, as NAMED INPUTS
  (cited result; reported to Debraj), and the resulting bound on the blockwise comparison error
  `blkX` of the inner and moved chains.

  For a block `J` and threshold `s`, `G_J = P((A g)_j > s, j ∈ J)` (population Gaussian,
  `κ I ⪯ A Aᵀ ⪯ K I`), and `‖Δ‖_J = Σ_{j,l∈J} |Δ_{jl}|`.
  * `BlockD4First`: the first-order covariance term of a block satisfies
    `|HJf_J(Δ)| ≤ Cb^{|J|} ‖Δ‖_J (1 + log(1/G_J)) G_J`
    (paper, §2: "a single derivative of order u costs at most C(1+log(1/G_J))^{u/2} G_J").
  * `BlockD4Second`: if `‖Δ‖_J (1 + log(1/G_J)) ≤ c₀` with `Δ = A'A'ᵀ - AAᵀ`, then
    `|G_J(A') - G_J(A) - HJf_J(Δ)| ≤ Cb^{|J|} ‖Δ‖_J² (1 + log(1/G_J))² G_J`.
  `A'` may be singular (it is the sample lift covariance), only its `J`-block enters.
-/
import SelfNormalized.Section814BlockHess

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {p : ℕ}

/-- Block `ℓ¹` size of a covariance perturbation. -/
def blockNorm (Δ : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) : ℝ :=
  ∑ j ∈ J, ∑ l ∈ J, |Δ j l|

theorem blockNorm_nonneg (Δ : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) :
    0 ≤ blockNorm Δ J :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Block exceedance probability of the Gaussian `A g`. -/
def blockG (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (s : ℝ) : ℝ :=
  maskMass (standardArray p) univ (correlatedObservation A) J s

theorem blockG_nonneg (A : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) (s : ℝ) :
    0 ≤ blockG A J s := by
  unfold blockG maskMass; rw [if_pos (subset_univ J)]; exact measureReal_nonneg

theorem maskMass_eq_blockG (S : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ)
    {J : Finset (Fin p)} (hJ : J ⊆ S) (s : ℝ) :
    maskMass (standardArray p) S (correlatedObservation A) J s = blockG A J s := by
  unfold blockG maskMass; rw [if_pos hJ, if_pos (subset_univ J)]

/-- The logarithmic weight `1 + log(1/G)`. -/
def logW (G : ℝ) : ℝ := 1 + Real.log (1 / G)

/-- Population conditions: smoothing split `AAᵀ = BmBmᵀ + λI` and `κI ⪯ AAᵀ ⪯ KI`. -/
def PopFactor (κ K : ℝ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧
  (∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 = ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) ∧
  (∀ r : Fin p → ℝ, κ * ∑ j, r j ^ 2 ≤ ∑ l, (∑ j, r j * A j l) ^ 2 ∧
    ∑ l, (∑ j, r j * A j l) ^ 2 ≤ K * ∑ j, r j ^ 2)

/-- **Named input ([18, Lemma D.4], first derivatives on blocks).** -/
def BlockD4First (κ K Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A Bm Δ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s : ℝ), 0 ≤ s →
      |HJf lam (-(s • ones p)) Bm Δ J| ≤
        Cb ^ J.card * blockNorm Δ J * logW (blockG A J s) * blockG A J s

/-- **Named input ([18, Lemma D.4], second-order covariance perturbation on blocks).** -/
def BlockD4Second (κ K c₀ Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A A' Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s : ℝ), 0 ≤ s →
      blockNorm (fun j l => ∑ a, A' j a * A' l a - ∑ a, A j a * A l a) J *
        logW (blockG A J s) ≤ c₀ →
      |blockG A' J s - blockG A J s -
          HJf lam (-(s • ones p)) Bm (fun j l => ∑ a, A' j a * A' l a - ∑ a, A j a * A l a) J| ≤
        Cb ^ J.card * blockNorm (fun j l => ∑ a, A' j a * A' l a - ∑ a, A j a * A l a) J ^ 2 *
          logW (blockG A J s) ^ 2 * blockG A J s

/-- First-order block majorant. -/
def blkT1 (Cb : ℝ) (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * blockNorm Δ J * logW (blockG A J s) * blockG A J s

/-- Second-order block majorant. -/
def blkT2 (Cb : ℝ) (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * blockNorm Δ J ^ 2 * logW (blockG A J s) ^ 2 * blockG A J s

theorem blkT2_nonneg {Cb : ℝ} (hCb : 0 ≤ Cb) (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ)
    (J : Finset (Fin p)) : 0 ≤ blkT2 Cb A Δ s J := by
  unfold blkT2
  have := blockG_nonneg A J s
  positivity

/-- **The block hypothesis `hQJ` of the inner/moved chains from [18, D.4].** -/
theorem hQJ_of_D4 {κ K c₀ Cb : ℝ} (hD : BlockD4Second κ K c₀ Cb)
    (A A' Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    (Δ : Matrix (Fin p) (Fin p) ℝ) (hΔ : ∀ j l, Δ j l = ∑ a, A' j a * A' l a - ∑ a, A j a * A l a)
    (S : Finset (Fin p)) (k : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsmall : ∀ J, J ⊆ S → J.card ≤ k + 1 → blockNorm Δ J * logW (blockG A J s) ≤ c₀) :
    ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray p) S (correlatedObservation A') J s -
        maskMass (standardArray p) S (correlatedObservation A) J s -
        HJf lam (-(s • ones p)) Bm Δ J| ≤ blkT2 Cb A Δ s J := fun J hJ hc => by
  have eΔ : Δ = fun j l => ∑ a, A' j a * A' l a - ∑ a, A j a * A l a := funext fun j => funext (hΔ j)
  rw [maskMass_eq_blockG S A' hJ, maskMass_eq_blockG S A hJ]
  have h := hsmall J hJ hc
  rw [eΔ] at h ⊢
  exact hD p A A' Bm lam hP J s hs h

/-- **Size of the blockwise comparison error.** With `HJ = HJf` and `Q = blkT2`, the error
`blkX` of `retained_full_d2G` / `moved_full_block` (with `Hv` the full first-order term) is at
most the first-order majorants of the top level and of all blocks that are large or meet a
deleted column, plus the second-order majorants of the small kept blocks. -/
theorem blkX_le_D4 {κ K Cb : ℝ} (hD : BlockD4First κ K Cb)
    (A Bm Δ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    (S : Finset (Fin p)) (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    blkX S k (HJf lam (-(s • ones p)) Bm Δ) (blkT2 Cb A Δ s)
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones p)) Bm j l) / 2) ≤
      (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
          if J ⊆ S then blkT1 Cb A Δ s J + blkT2 Cb A Δ s J else 0) +
        decErr S (blkT2 Cb A Δ s) k +
        ∑ J ∈ (univ : Finset (Fin p)).powerset,
          if J.card ≤ k + 1 ∧ J ⊆ S then 0 else blkT1 Cb A Δ s J := by
  unfold blkX
  have h1 : ∀ J, |HJf lam (-(s • ones p)) Bm Δ J| ≤ blkT1 Cb A Δ s J := fun J =>
    hD p A Bm Δ lam hP J s hs
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · refine Finset.sum_le_sum fun J _ => ?_
    split_ifs
    · linarith [h1 J]
    · exact le_rfl
  · rw [fullH_expand hP.1]
    refine (fullH_sieve_le S _ k).trans (Finset.sum_le_sum fun J _ => ?_)
    split_ifs
    · exact le_rfl
    · exact h1 J

theorem card_poly3 (m : ℕ) : (m : ℝ) ^ 2 * (1 + m) ≤ 8 ^ m := by
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : (1 + (m : ℝ)) ≤ 2 ^ m := by
    exact_mod_cast (show 1 + m ≤ 2 ^ m by have := Nat.lt_two_pow_self (n := m); omega)
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) ^ 2 * (1 + m) ≤ (2 ^ m) ^ 2 * 2 ^ m :=
        mul_le_mul (pow_le_pow_left₀ h0 h1 2) h2 (by positivity) (by positivity)
    _ = 8 ^ m := by rw [← pow_mul, ← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf

theorem card_poly6 (m : ℕ) : (m : ℝ) ^ 4 * (1 + m) ^ 2 ≤ 64 ^ m := by
  have h := card_poly3 m
  have h0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (1 + m) := by positivity
  calc (m : ℝ) ^ 4 * (1 + m) ^ 2 = ((m : ℝ) ^ 2 * (1 + m)) ^ 2 := by ring
    _ ≤ (8 ^ m) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 64 ^ m := by rw [← pow_mul, show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm]

theorem blockNorm_le (Δ : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) {ε : ℝ}
    (h : ∀ j ∈ J, ∀ l ∈ J, |Δ j l| ≤ ε) : blockNorm Δ J ≤ (J.card : ℝ) ^ 2 * ε := by
  unfold blockNorm
  calc ∑ j ∈ J, ∑ l ∈ J, |Δ j l| ≤ ∑ _j ∈ J, ∑ _l ∈ J, ε :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => h j hj l hl
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Per-block first-order majorant in explicit form. -/
theorem blkT1_le {Cb ε ω : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (hω : 0 ≤ ω)
    (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (J : Finset (Fin p))
    (hΔ : ∀ j ∈ J, ∀ l ∈ J, |Δ j l| ≤ ε) (hW : logW (blockG A J s) ≤ ω * (1 + J.card)) :
    blkT1 Cb A Δ s J ≤ ε * ω * ((8 * Cb) ^ J.card * blockG A J s) := by
  unfold blkT1
  have hG := blockG_nonneg A J s
  have hb := blockNorm_le Δ J hΔ
  have hb0 := blockNorm_nonneg Δ J
  have hW0 : 0 ≤ logW (blockG A J s) ∨ logW (blockG A J s) < 0 := le_or_lt _ _
  have hp := card_poly3 J.card
  have hC : 0 ≤ Cb ^ J.card := pow_nonneg hCb _
  rcases hW0 with hW0 | hW0
  · calc Cb ^ J.card * blockNorm Δ J * logW (blockG A J s) * blockG A J s
          ≤ Cb ^ J.card * ((J.card : ℝ) ^ 2 * ε) * (ω * (1 + J.card)) * blockG A J s := by
          gcongr
      _ = ε * ω * (Cb ^ J.card * ((J.card : ℝ) ^ 2 * (1 + J.card)) * blockG A J s) := by ring
      _ ≤ ε * ω * (Cb ^ J.card * 8 ^ J.card * blockG A J s) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · have : Cb ^ J.card * blockNorm Δ J * logW (blockG A J s) * blockG A J s ≤ 0 := by
      have := mul_nonneg (mul_nonneg hC hb0) hG
      nlinarith
    exact this.trans (by positivity)

/-- Per-block second-order majorant in explicit form. -/
theorem blkT2_le {Cb ε ω : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (hω : 0 ≤ ω)
    (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (J : Finset (Fin p))
    (hΔ : ∀ j ∈ J, ∀ l ∈ J, |Δ j l| ≤ ε) (hW0 : 0 ≤ logW (blockG A J s))
    (hW : logW (blockG A J s) ≤ ω * (1 + J.card)) :
    blkT2 Cb A Δ s J ≤ ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) := by
  unfold blkT2
  have hG := blockG_nonneg A J s
  have hb := blockNorm_le Δ J hΔ
  have hb0 := blockNorm_nonneg Δ J
  have hp := card_poly6 J.card
  calc Cb ^ J.card * blockNorm Δ J ^ 2 * logW (blockG A J s) ^ 2 * blockG A J s
        ≤ Cb ^ J.card * ((J.card : ℝ) ^ 2 * ε) ^ 2 * (ω * (1 + J.card)) ^ 2 * blockG A J s := by
        gcongr
    _ = ε ^ 2 * ω ^ 2 * (Cb ^ J.card * ((J.card : ℝ) ^ 4 * (1 + J.card) ^ 2) * blockG A J s) := by
        ring
    _ ≤ ε ^ 2 * ω ^ 2 * (Cb ^ J.card * 64 ^ J.card * blockG A J s) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Weighted block sum of the population Gaussian. -/
def blockSum (A : Matrix (Fin p) (Fin p) ℝ) (s z : ℝ) (𝒥 : Finset (Finset (Fin p))) : ℝ :=
  ∑ J ∈ 𝒥, z ^ J.card * blockG A J s

/-- **Explicit size of the blockwise comparison error.** `ε` bounds the perturbation on kept
columns, `E∞` everywhere; `ω (1 + |J|)` bounds the logarithmic weight. -/
theorem blkX_explicit {κ K Cb ε E ω : ℝ} (hD : BlockD4First κ K Cb) (hCb : 0 ≤ Cb)
    (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω)
    (A Bm Δ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    (S : Finset (Fin p)) (k : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hΔS : ∀ j ∈ S, ∀ l ∈ S, |Δ j l| ≤ ε) (hΔ : ∀ j l, |Δ j l| ≤ E)
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card)) :
    blkX S k (HJf lam (-(s • ones p)) Bm Δ) (blkT2 Cb A Δ s)
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones p)) Bm j l) / 2) ≤
      (ε * ω + ε ^ 2 * ω ^ 2) *
          blockSum A s (64 * Cb) ((univ : Finset (Fin p)).powersetCard (k + 1)) +
        ε ^ 2 * ω ^ 2 * blockSum A s (64 * Cb) (univ : Finset (Fin p)).powerset +
        ε * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => k + 1 < J.card)) +
        E * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) := by
  classical
  refine (blkX_le_D4 hD A Bm Δ lam hP S k s hs).trans ?_
  have hG : ∀ J, 0 ≤ blockG A J s := fun J => blockG_nonneg A J s
  have hz : ∀ (J : Finset (Fin p)), (8 * Cb) ^ J.card ≤ (64 * Cb) ^ J.card := fun J =>
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have t1S : ∀ J, J ⊆ S → blkT1 Cb A Δ s J ≤ ε * ω * ((8 * Cb) ^ J.card * blockG A J s) :=
    fun J hJ => blkT1_le hCb hε hω A Δ s J (fun j hj l hl => hΔS j (hJ hj) l (hJ hl)) (hW J)
  have t1 : ∀ J, blkT1 Cb A Δ s J ≤ E * ω * ((8 * Cb) ^ J.card * blockG A J s) :=
    fun J => blkT1_le hCb (hε.trans hεE) hω A Δ s J (fun j _ l _ => hΔ j l) (hW J)
  have t2S : ∀ J, J ⊆ S → blkT2 Cb A Δ s J ≤ ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) :=
    fun J hJ => blkT2_le hCb hε hω A Δ s J (fun j hj l hl => hΔS j (hJ hj) l (hJ hl)) (hW0 J) (hW J)
  have hT2 : ∀ J, 0 ≤ blkT2 Cb A Δ s J := fun J => blkT2_nonneg hCb A Δ s J
  -- top level
  have e1 : (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
      if J ⊆ S then blkT1 Cb A Δ s J + blkT2 Cb A Δ s J else 0) ≤
      (ε * ω + ε ^ 2 * ω ^ 2) *
        blockSum A s (64 * Cb) ((univ : Finset (Fin p)).powersetCard (k + 1)) := by
    unfold blockSum; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    have hzJ := mul_le_mul_of_nonneg_right (hz J) (hG J)
    split_ifs with h
    · have a1 := t1S J h; have a2 := t2S J h
      have : 0 ≤ ε * ω := by positivity
      nlinarith
    · have : 0 ≤ (64 * Cb) ^ J.card * blockG A J s := mul_nonneg (by positivity) (hG J)
      positivity
  -- second order
  have e2 : decErr S (blkT2 Cb A Δ s) k ≤
      ε ^ 2 * ω ^ 2 * blockSum A s (64 * Cb) (univ : Finset (Fin p)).powerset := by
    unfold decErr blockSum
    rw [Finset.mul_sum, Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion]
    have hle : ∀ i, (∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        if J ⊆ S then blkT2 Cb A Δ s J else 0) ≤
        ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) := fun i =>
      Finset.sum_le_sum fun J _ => by
        split_ifs with h
        · exact t2S J h
        · have : 0 ≤ (64 * Cb) ^ J.card * blockG A J s := mul_nonneg (by positivity) (hG J)
          positivity
    have hnn : ∀ i, 0 ≤ ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) := fun i =>
      Finset.sum_nonneg fun J _ => by
        have : 0 ≤ (64 * Cb) ^ J.card * blockG A J s := mul_nonneg (by positivity) (hG J)
        positivity
    have hz0 : ∀ i, p < i → (univ : Finset (Fin p)).powersetCard i = ∅ := fun i hi =>
      Finset.powersetCard_eq_empty.mpr (by simpa using hi)
    calc ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          (if J ⊆ S then blkT2 Cb A Δ s J else 0)
        ≤ ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) := Finset.sum_le_sum fun i _ => hle i
      _ ≤ ∑ i ∈ range (p + k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset.mpr (by omega)) fun i _ _ => hnn i
      _ = ∑ i ∈ range (univ : Finset (Fin p)).card.succ,
          ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          ε ^ 2 * ω ^ 2 * ((64 * Cb) ^ J.card * blockG A J s) := by
          symm
          refine Finset.sum_subset (fun i hi => ?_) fun i hi hn => ?_
          · simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin] at hi ⊢; omega
          · simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin] at hn
            rw [hz0 i (by omega), Finset.sum_empty]
  -- tail
  have e3 : (∑ J ∈ (univ : Finset (Fin p)).powerset,
      if J.card ≤ k + 1 ∧ J ⊆ S then 0 else blkT1 Cb A Δ s J) ≤
      ε * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => k + 1 < J.card)) +
        E * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) := by
    unfold blockSum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J _ => ?_
    have h0 : 0 ≤ (8 * Cb) ^ J.card * blockG A J s := mul_nonneg (by positivity) (hG J)
    have hεω : 0 ≤ ε * ω := by positivity
    have hEω : 0 ≤ E * ω := mul_nonneg (hε.trans hεE) hω
    by_cases hS : J ⊆ S
    · by_cases hc : J.card ≤ k + 1
      · simp only [hc, hS, and_self, if_true, not_true_eq_false, if_false]
        have : ¬ (k + 1 < J.card) := by omega
        simp only [this, if_false]; nlinarith
      · have hc' : k + 1 < J.card := by omega
        simp only [hc, hS, and_true, if_false, hc', if_true, not_true_eq_false]
        have := t1S J hS
        nlinarith
    · simp only [hS, and_false, if_false, not_false_eq_true, if_true]
      have := t1 J
      split_ifs <;> nlinarith
  linarith

end Section811
end OrdinaryWildThreeHalves
