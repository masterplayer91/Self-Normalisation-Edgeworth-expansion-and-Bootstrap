/-
  Population block sums for the blockwise comparison (Theorem 4.2).
  `Σ_J z^{|J|} G_J = E (1+z)^N` (Debraj's `weighted_intersections`) is bounded by the count
  moment generating function (`gauss_count_mgf`): `≤ exp(((1+z)^K - 1)(-log η))` when the
  Gaussian maximum CDF at `s` is at least `η`. Level and large-block sums gain `(z/z')^m`.
  Blocks meeting a deleted column are charged to that column.
-/
import SelfNormalized.Section814BlockD4
import SelfNormalized.Section813CountMGF

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {p : ℕ}

/-- The count mgf price. -/
def mgfPrice (K z η : ℝ) : ℝ := exp (((1 + z) ^ K - 1) * (-log η))

theorem blockSum_all_le (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {K z η s : ℝ}
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (Kp : 0 < K) (zp : 0 ≤ z) (ep : 0 < η)
    (central : η ≤ (standardArray (p + 1)).real {g | ∀ j, correlatedObservation A g j ≤ s}) :
    blockSum A s z (univ : Finset (Fin (p + 1))).powerset ≤ mgfPrice K z η := by
  classical
  haveI : IsProbabilityMeasure (standardArray (p + 1)) :=
    Measure.pi.instIsProbabilityMeasure _
  have hw := weighted_intersections (standardArray (p + 1)) (correlatedObservation A)
    (fun j => by unfold correlatedObservation; fun_prop) s z
  have hm := gauss_count_mgf A hunit hspec Kp zp ep (fun _ => s) central
  unfold blockSum mgfPrice
  have e : (∑ J ∈ (univ : Finset (Fin (p + 1))).powerset, z ^ J.card * blockG A J s) =
      ∑ J : Finset (Fin (p + 1)), z ^ J.card *
        (standardArray (p + 1)).real (exceed (correlatedObservation A) J s) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold blockG maskMass; rw [if_pos (subset_univ J)]
  rw [e, hw]; exact hm

/-- A sub-family of blocks whose sizes are at least `m` gains `(z/z')^m`. -/
theorem blockSum_large_le (A : Matrix (Fin p) (Fin p) ℝ) {z z' s : ℝ} (hz : 0 ≤ z) (hz' : 0 < z')
    (hzz : z ≤ z') (m : ℕ) (𝒥 : Finset (Finset (Fin p))) (hm : ∀ J ∈ 𝒥, m ≤ J.card) :
    blockSum A s z 𝒥 ≤ (z / z') ^ m * blockSum A s z' (univ : Finset (Fin p)).powerset := by
  classical
  unfold blockSum
  have hq : z / z' ≤ 1 := (div_le_one hz').mpr hzz
  have hq0 : 0 ≤ z / z' := div_nonneg hz hz'.le
  calc ∑ J ∈ 𝒥, z ^ J.card * blockG A J s
      ≤ ∑ J ∈ 𝒥, (z / z') ^ m * (z' ^ J.card * blockG A J s) :=
        Finset.sum_le_sum fun J hJ => by
          have e : z ^ J.card = (z / z') ^ J.card * z' ^ J.card := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hz'.ne')]
          rw [e, mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq (hm J hJ))
            (mul_nonneg (pow_nonneg hz'.le _) (blockG_nonneg A J s))
    _ = (z / z') ^ m * ∑ J ∈ 𝒥, z' ^ J.card * blockG A J s := by rw [Finset.mul_sum]
    _ ≤ (z / z') ^ m * ∑ J ∈ (univ : Finset (Fin p)).powerset, z' ^ J.card * blockG A J s := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
        rw [Finset.powerset_univ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ 𝒥) fun J _ _ =>
          mul_nonneg (pow_nonneg hz'.le _) (blockG_nonneg A J s)

/-- Blocks meeting a deleted column are charged to that column. -/
theorem blockSum_deleted_le (A : Matrix (Fin p) (Fin p) ℝ) {z s : ℝ} (hz : 0 ≤ z)
    (S : Finset (Fin p)) :
    blockSum A s z ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) ≤
      ∑ d ∈ univ.filter (fun d => d ∉ S),
        blockSum A s z ((univ : Finset (Fin p)).powerset.filter (fun J => d ∈ J)) := by
  classical
  unfold blockSum
  rw [Finset.sum_filter, Finset.sum_congr rfl fun d _ => Finset.sum_filter _ _, Finset.sum_comm]
  refine Finset.sum_le_sum fun J _ => ?_
  have h0 : 0 ≤ z ^ J.card * blockG A J s := mul_nonneg (pow_nonneg hz _) (blockG_nonneg A J s)
  have hR : 0 ≤ ∑ d ∈ univ.filter (fun d => d ∉ S),
      (if d ∈ J then z ^ J.card * blockG A J s else 0) :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> simp [h0]
  by_cases hJ : J ⊆ S
  · rw [if_neg (not_not.mpr hJ)]; exact hR
  · rw [if_pos hJ]
    obtain ⟨d, hdJ, hdS⟩ := Finset.not_subset.mp hJ
    have : z ^ J.card * blockG A J s =
        if d ∈ J then z ^ J.card * blockG A J s else 0 := by rw [if_pos hdJ]
    refine le_trans (le_of_eq this) ?_
    exact Finset.single_le_sum (s := univ.filter (fun d => d ∉ S))
      (f := fun d => if d ∈ J then z ^ J.card * blockG A J s else 0)
      (fun d _ => by dsimp only; split_ifs <;> simp [h0])
      (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdS⟩)

/-- **Logarithmic weight of a population block** (orthant floor, Debraj's
`gaussian_orthant_floor` on the block precision). -/
theorem logW_blockG_le {P : ProbabilityMeasure (Vec p)} {M κ K : ℝ} (data : dataClass P M κ K)
    (kp : 0 < κ) (Kp : 0 < K) (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (J : Finset (Fin p)) {s : ℝ} (hs : 0 ≤ s) :
    0 < blockG A J s ∧ 0 ≤ logW (blockG A J s) ∧
    logW (blockG A J s) ≤
      (1 + (s + 1) ^ 2 / (2 * κ) + |Real.log (Real.sqrt (π / ((1 / K) / 2)))|) * (1 + J.card) := by
  classical
  have hG : blockG A J s = upperIntersection A J s := by
    unfold blockG maskMass upperIntersection; rw [if_pos (subset_univ J)]
  have hpi := population_intersection_precision P data kp Kp A fac J s
  let e : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding
  have sp := population_block_inverse_spectrum P data kp Kp e
  obtain ⟨_, _, _, hb⟩ := sp
  have hfl := SelfNormalized.GaussianOrthant.gaussian_orthant_floor
    ((blockPopulation P (coreIndex J))⁻¹ : Matrix (Fin J.card) (Fin J.card) ℝ)
    (c := 1 / K) (B := 1 / κ) (h := s) (by positivity) (by positivity) hs
    (fun z => (hb z).1) (fun z => (hb z).2) (fun _ => s) (fun _ => by rw [abs_of_nonneg hs])
  have hfl' : _ ≤ WildOrthantGeometry.gaussianOrthantMass
      ((blockPopulation P (coreIndex J))⁻¹ : Matrix (Fin J.card) (Fin J.card) ℝ) (fun _ => s) := hfl
  rw [← hpi, ← hG] at hfl'
  clear hfl
  have hfl := hfl'
  set G := blockG A J s
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hfl
  have hG1 : G ≤ 1 := by
    haveI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
    rw [hG]; exact measureReal_le_one
  set k : ℝ := (J.card : ℝ)
  have hlog : -Real.log G ≤ (1 / κ) * (k * (s + 1) ^ 2) / 2 +
      k * Real.log (Real.sqrt (π / ((1 / K) / 2))) := by
    have hl := Real.log_le_log (by positivity) hfl
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hl
    have e : ((J.card : ℕ) : ℝ) = k := rfl
    rw [e] at hl
    linarith
  set c := Real.log (Real.sqrt (π / ((1 / K) / 2)))
  have hk : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨hG0, ?_, ?_⟩
  · unfold logW
    rw [one_div, Real.log_inv]
    have := Real.log_nonpos hG0.le hG1
    linarith
  · unfold logW
    rw [one_div, Real.log_inv]
    have h1 : (1 / κ) * (k * (s + 1) ^ 2) / 2 = (s + 1) ^ 2 / (2 * κ) * k := by
      field_simp; ring
    have h2 : k * c ≤ |c| * k := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self c) hk
    have h3 : 0 ≤ (s + 1) ^ 2 / (2 * κ) := by positivity
    have h4 := abs_nonneg c
    nlinarith

theorem card_poly4 (m : ℕ) : (m : ℝ) ^ 2 * (1 + m) ^ 2 ≤ 16 ^ m := by
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : (1 + (m : ℝ)) ≤ 2 ^ m := by
    exact_mod_cast (show 1 + m ≤ 2 ^ m by have := Nat.lt_two_pow_self (n := m); omega)
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) ^ 2 * (1 + m) ^ 2 ≤ (2 ^ m) ^ 2 * (2 ^ m) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ h0 h1 2) (pow_le_pow_left₀ (by positivity) h2 2)
          (by positivity) (by positivity)
    _ = 16 ^ m := by
        rw [← pow_mul, ← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf

theorem blockNorm_sq_le (Δ : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) :
    blockNorm Δ J ^ 2 ≤ (J.card : ℝ) ^ 2 * ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2 := by
  unfold blockNorm
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (J ×ˢ J) (fun _ => (1 : ℝ)) (fun q => |Δ q.1 q.2|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  calc _ ≤ _ := hcs
    _ = _ := by push_cast; ring

/-- Population pair weight: weighted mass of the blocks containing both `j` and `l`. -/
def pairW (A : Matrix (Fin p) (Fin p) ℝ) (s z : ℝ) (j l : Fin p) : ℝ :=
  blockSum A s z ((univ : Finset (Fin p)).powerset.filter (fun J => j ∈ J ∧ l ∈ J))

/-- Second-order majorant summed over kept blocks: a quadratic form in the perturbation with
deterministic population weights. -/
theorem sum_blkT2_le {Cb ω : ℝ} (hCb : 0 ≤ Cb) (hω : 0 ≤ ω)
    (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (S : Finset (Fin p))
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (𝒥 : Finset (Finset (Fin p))) (h𝒥 : ∀ J ∈ 𝒥, J ⊆ S) :
    ∑ J ∈ 𝒥, blkT2 Cb A Δ s J ≤
      ω ^ 2 * ∑ j ∈ S, ∑ l ∈ S, Δ j l ^ 2 * pairW A s (16 * Cb) j l := by
  classical
  have hG : ∀ J, 0 ≤ blockG A J s := fun J => blockG_nonneg A J s
  have step : ∀ J, blkT2 Cb A Δ s J ≤
      ω ^ 2 * ((16 * Cb) ^ J.card * blockG A J s * ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2) := fun J => by
    unfold blkT2
    have hb := blockNorm_sq_le Δ J
    have hq : 0 ≤ ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hw2 : logW (blockG A J s) ^ 2 ≤ (ω * (1 + J.card)) ^ 2 :=
      pow_le_pow_left₀ (hW0 J) (hW J) 2
    have hp := card_poly4 J.card
    calc Cb ^ J.card * blockNorm Δ J ^ 2 * logW (blockG A J s) ^ 2 * blockG A J s
        ≤ Cb ^ J.card * ((J.card : ℝ) ^ 2 * ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2) *
            (ω * (1 + J.card)) ^ 2 * blockG A J s := by
          have := pow_nonneg hCb J.card
          have := hG J
          gcongr
      _ = ω ^ 2 * (Cb ^ J.card * ((J.card : ℝ) ^ 2 * (1 + J.card) ^ 2) * blockG A J s *
            ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2) := by ring
      _ ≤ ω ^ 2 * (Cb ^ J.card * 16 ^ J.card * blockG A J s * ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2) := by
          have := pow_nonneg hCb J.card
          have := hG J
          gcongr
      _ = _ := by rw [mul_pow]; ring
  refine (Finset.sum_le_sum fun J _ => step J).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ω)
  unfold pairW blockSum
  -- exchange the order of summation
  have e1 : ∀ J ∈ 𝒥, (16 * Cb) ^ J.card * blockG A J s * ∑ j ∈ J, ∑ l ∈ J, Δ j l ^ 2 =
      ∑ j ∈ S, ∑ l ∈ S, if j ∈ J ∧ l ∈ J then
        Δ j l ^ 2 * ((16 * Cb) ^ J.card * blockG A J s) else 0 := fun J hJ => by
    rw [Finset.mul_sum]
    have hJS := h𝒥 J hJ
    rw [← Finset.sum_subset hJS (fun j _ hj => ?_)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum, ← Finset.sum_subset hJS (fun l _ hl => ?_)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [if_pos ⟨hj, hl⟩]; ring
      · rw [if_neg (fun h => hl h.2)]
    · exact Finset.sum_eq_zero fun l _ => by rw [if_neg (fun h => hj h.1)]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  have hnn : ∀ J, 0 ≤ (16 * Cb) ^ J.card * blockG A J s := fun J =>
    mul_nonneg (pow_nonneg (by positivity) _) (hG J)
  calc ∑ J ∈ 𝒥, (if j ∈ J ∧ l ∈ J then Δ j l ^ 2 * ((16 * Cb) ^ J.card * blockG A J s) else 0)
      ≤ ∑ J ∈ (univ : Finset (Fin p)).powerset,
          (if j ∈ J ∧ l ∈ J then Δ j l ^ 2 * ((16 * Cb) ^ J.card * blockG A J s) else 0) := by
        rw [Finset.powerset_univ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun J _ _ => by
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (hnn J)
          · exact le_rfl
    _ = _ := by
        refine Finset.sum_congr rfl fun J _ => ?_
        split_ifs <;> simp

/-- **Explicit size of the blockwise comparison error, second order as a weighted quadratic
form.** -/
theorem blkX_explicit2 {κ K Cb ε E ω : ℝ} (hD : BlockD4First κ K Cb) (hCb : 0 ≤ Cb)
    (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω)
    (A Bm Δ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    (S : Finset (Fin p)) (k : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hΔS : ∀ j ∈ S, ∀ l ∈ S, |Δ j l| ≤ ε) (hΔ : ∀ j l, |Δ j l| ≤ E)
    (hW0 : ∀ J, 0 ≤ logW (blockG A J s)) (hW : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card)) :
    blkX S k (HJf lam (-(s • ones p)) Bm Δ) (blkT2 Cb A Δ s)
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones p)) Bm j l) / 2) ≤
      ε * ω * blockSum A s (8 * Cb) ((univ : Finset (Fin p)).powersetCard (k + 1)) +
        2 * (ω ^ 2 * ∑ j ∈ S, ∑ l ∈ S, Δ j l ^ 2 * pairW A s (16 * Cb) j l) +
        ε * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => k + 1 < J.card)) +
        E * ω * blockSum A s (8 * Cb)
          ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) := by
  classical
  refine (blkX_le_D4 hD A Bm Δ lam hP S k s hs).trans ?_
  have hG : ∀ J, 0 ≤ blockG A J s := fun J => blockG_nonneg A J s
  have t1S : ∀ J, J ⊆ S → blkT1 Cb A Δ s J ≤ ε * ω * ((8 * Cb) ^ J.card * blockG A J s) :=
    fun J hJ => blkT1_le hCb hε hω A Δ s J (fun j hj l hl => hΔS j (hJ hj) l (hJ hl)) (hW J)
  have t1 : ∀ J, blkT1 Cb A Δ s J ≤ E * ω * ((8 * Cb) ^ J.card * blockG A J s) :=
    fun J => blkT1_le hCb (hε.trans hεE) hω A Δ s J (fun j _ l _ => hΔ j l) (hW J)
  have hT2 : ∀ J, 0 ≤ blkT2 Cb A Δ s J := fun J => blkT2_nonneg hCb A Δ s J
  set Qf := ω ^ 2 * ∑ j ∈ S, ∑ l ∈ S, Δ j l ^ 2 * pairW A s (16 * Cb) j l
  -- all small kept blocks
  have hall : ∀ 𝒥 : Finset (Finset (Fin p)), (∑ J ∈ 𝒥, if J ⊆ S then blkT2 Cb A Δ s J else 0) ≤ Qf :=
    fun 𝒥 => by
      rw [← Finset.sum_filter]
      exact sum_blkT2_le hCb hω A Δ s S hW0 hW _ fun J hJ => (Finset.mem_filter.mp hJ).2
  have e1 : (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
      if J ⊆ S then blkT1 Cb A Δ s J + blkT2 Cb A Δ s J else 0) ≤
      ε * ω * blockSum A s (8 * Cb) ((univ : Finset (Fin p)).powersetCard (k + 1)) + Qf := by
    have hsplit : (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
        if J ⊆ S then blkT1 Cb A Δ s J + blkT2 Cb A Δ s J else 0) =
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
          if J ⊆ S then blkT1 Cb A Δ s J else 0) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
          if J ⊆ S then blkT2 Cb A Δ s J else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun J _ => ?_; split_ifs <;> ring
    rw [hsplit]
    refine add_le_add ?_ (hall _)
    unfold blockSum; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    split_ifs with h
    · exact t1S J h
    · have : 0 ≤ (8 * Cb) ^ J.card * blockG A J s := mul_nonneg (by positivity) (hG J)
      positivity
  have e2 : decErr S (blkT2 Cb A Δ s) k ≤ Qf := by
    unfold decErr
    have hnn : ∀ i, 0 ≤ ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        (if J ⊆ S then blkT2 Cb A Δ s J else 0) := fun i =>
      Finset.sum_nonneg fun J _ => by split_ifs <;> simp [hT2 J]
    have hz0 : ∀ i, p < i → (univ : Finset (Fin p)).powersetCard i = ∅ := fun i hi =>
      Finset.powersetCard_eq_empty.mpr (by simpa using hi)
    calc ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          (if J ⊆ S then blkT2 Cb A Δ s J else 0)
        ≤ ∑ i ∈ range (p + k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          (if J ⊆ S then blkT2 Cb A Δ s J else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset.mpr (by omega)) fun i _ _ => hnn i
      _ = ∑ i ∈ range (univ : Finset (Fin p)).card.succ,
          ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          (if J ⊆ S then blkT2 Cb A Δ s J else 0) := by
          symm
          refine Finset.sum_subset (fun i hi => ?_) fun i hi hn => ?_
          · simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin] at hi ⊢; omega
          · simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin] at hn
            rw [hz0 i (by omega), Finset.sum_empty]
      _ = ∑ J ∈ (univ : Finset (Fin p)).powerset, (if J ⊆ S then blkT2 Cb A Δ s J else 0) := by
          rw [Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion]
      _ ≤ Qf := hall _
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
