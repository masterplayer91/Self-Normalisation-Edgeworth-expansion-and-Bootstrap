/-
  Threshold-Lipschitz bounds for the inner correction (decision 2026-12-12: named Gaussian input
  + proved data part).

  NAMED INPUT `BlockD4Shift` ([18, Lemma D.4], one more threshold derivative of the population
  block Hessian functional): for `s, t ≥ 0`, `|s - t| ≤ 1`, with `G₀ = G_J(min s t)`,
  `|HJf(s, Δ, J) - HJf(t, Δ, J)| ≤ Cb^|J| ‖Δ‖_J logW(G₀)^{3/2} G₀ |s - t|`.

  Proved: the Hessian part of the inner correction at two thresholds, `hess_shift_raw`
  (perturbation change through `BlockD4First`, threshold change through `BlockD4Shift`).
-/
import SelfNormalized.Section814BlockXD
import SelfNormalized.Section814BlockEdge
import SelfNormalized.Section814ILEdge

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {p : ℕ}

/-- **Named input ([18, Lemma D.4], threshold derivative of the block Hessian functional).** -/
def BlockD4Shift (κ K Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A Bm Δ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s t : ℝ), 0 ≤ s → 0 ≤ t → |s - t| ≤ 1 →
      |HJf lam (-(s • ones p)) Bm Δ J - HJf lam (-(t • ones p)) Bm Δ J| ≤
        Cb ^ J.card * blockNorm Δ J * logW (blockG A J (min s t)) *
          Real.sqrt (logW (blockG A J (min s t))) * blockG A J (min s t) * |s - t|

theorem HJf_sub (lam : ℝ) (u : Fin p → ℝ) (Bm Δ₁ Δ₂ : Matrix (Fin p) (Fin p) ℝ)
    (J : Finset (Fin p)) :
    HJf lam u Bm Δ₁ J - HJf lam u Bm Δ₂ J = HJf lam u Bm (Δ₁ - Δ₂) J := by
  unfold HJf
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.sub_apply]; ring

/-- **Hessian part of the inner correction at two thresholds.** -/
theorem hess_shift_raw {κ K Cb : ℝ} (hD1 : BlockD4First κ K Cb) (hSh : BlockD4Shift κ K Cb)
    (A Bm Δs Δt : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : |s - t| ≤ 1) :
    |(∑ j, ∑ l, Δs j l * hessE lam (-(s • ones p)) Bm j l) / 2 -
        (∑ j, ∑ l, Δt j l * hessE lam (-(t • ones p)) Bm j l) / 2| ≤
      ∑ J ∈ (univ : Finset (Fin p)).powerset,
        (Cb ^ J.card * blockNorm (Δs - Δt) J * logW (blockG A J s) * blockG A J s +
          Cb ^ J.card * blockNorm Δt J * logW (blockG A J (min s t)) *
            Real.sqrt (logW (blockG A J (min s t))) * blockG A J (min s t) * |s - t|) := by
  rw [fullH_expand hP.1, fullH_expand hP.1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  have e : (-1 : ℝ) ^ J.card * HJf lam (-(s • ones p)) Bm Δs J -
      (-1 : ℝ) ^ J.card * HJf lam (-(t • ones p)) Bm Δt J =
      (-1 : ℝ) ^ J.card * ((HJf lam (-(s • ones p)) Bm Δs J - HJf lam (-(s • ones p)) Bm Δt J) +
        (HJf lam (-(s • ones p)) Bm Δt J - HJf lam (-(t • ones p)) Bm Δt J)) := by ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, HJf_sub]
  refine (abs_add _ _).trans (add_le_add ?_ ?_)
  · exact hD1 p A Bm (Δs - Δt) lam hP J s hs
  · exact hSh p A Bm Δt lam hP J s t hs ht hst

theorem blkTS_le {Cb ε ω : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (hω : 0 ≤ ω)
    (A Δ : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (J : Finset (Fin p))
    (hΔ : ∀ j ∈ J, ∀ l ∈ J, |Δ j l| ≤ ε) (hW0 : 0 ≤ logW (blockG A J s))
    (hW : logW (blockG A J s) ≤ ω * (1 + J.card)) :
    Cb ^ J.card * blockNorm Δ J * logW (blockG A J s) * Real.sqrt (logW (blockG A J s)) *
        blockG A J s ≤ ε * (ω * Real.sqrt ω) * ((16 * Cb) ^ J.card * blockG A J s) := by
  have hG := blockG_nonneg A J s
  have hb := blockNorm_le Δ J hΔ
  have hb0 := blockNorm_nonneg Δ J
  have hp := card_poly4 J.card
  have hC : 0 ≤ Cb ^ J.card := pow_nonneg hCb _
  have hm : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  have hsq : Real.sqrt (logW (blockG A J s)) ≤ Real.sqrt ω * (1 + J.card) := by
    calc Real.sqrt (logW (blockG A J s)) ≤ Real.sqrt (ω * (1 + J.card)) := Real.sqrt_le_sqrt hW
      _ = Real.sqrt ω * Real.sqrt (1 + J.card) := Real.sqrt_mul hω _
      _ ≤ Real.sqrt ω * (1 + J.card) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
  calc Cb ^ J.card * blockNorm Δ J * logW (blockG A J s) * Real.sqrt (logW (blockG A J s)) *
        blockG A J s
      ≤ Cb ^ J.card * ((J.card : ℝ) ^ 2 * ε) * (ω * (1 + J.card)) *
          (Real.sqrt ω * (1 + J.card)) * blockG A J s := by
        gcongr
    _ = ε * (ω * Real.sqrt ω) * (Cb ^ J.card * ((J.card : ℝ) ^ 2 * (1 + J.card) ^ 2) *
          blockG A J s) := by ring
    _ ≤ ε * (ω * Real.sqrt ω) * (Cb ^ J.card * 16 ^ J.card * blockG A J s) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Explicit Hessian shift.** `εD`/`ED` bound the perturbation change on kept / all entries,
`ε`/`E` the perturbation at `t`; logarithmic weights `≤ ω(1+|J|)` at `s` and at `min s t ≥ s₀`. -/
theorem hess_shift_explicit {κ K Cb : ℝ} (hD1 : BlockD4First κ K Cb) (hSh : BlockD4Shift κ K Cb)
    (hCb : 0 ≤ Cb) (A Bm Δs Δt : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam)
    {s t s₀ εD ED ε E ω : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : |s - t| ≤ 1) (h₀ : s₀ ≤ min s t)
    (S : Finset (Fin p)) (hεD : 0 ≤ εD) (hεDE : εD ≤ ED) (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω)
    (hDS : ∀ j ∈ S, ∀ l ∈ S, |(Δs - Δt) j l| ≤ εD) (hD : ∀ j l, |(Δs - Δt) j l| ≤ ED)
    (hTS : ∀ j ∈ S, ∀ l ∈ S, |Δt j l| ≤ ε) (hT : ∀ j l, |Δt j l| ≤ E)
    (hWs : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (hWm0 : ∀ J, 0 ≤ logW (blockG A J (min s t)))
    (hWm : ∀ J, logW (blockG A J (min s t)) ≤ ω * (1 + J.card)) :
    |(∑ j, ∑ l, Δs j l * hessE lam (-(s • ones p)) Bm j l) / 2 -
        (∑ j, ∑ l, Δt j l * hessE lam (-(t • ones p)) Bm j l) / 2| ≤
      (εD * ω + ε * (ω * Real.sqrt ω) * |s - t|) *
          blockSum A s₀ (16 * Cb) (univ : Finset (Fin p)).powerset +
        (ED * ω + E * (ω * Real.sqrt ω) * |s - t|) *
          blockSum A s₀ (16 * Cb) ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) := by
  classical
  refine (hess_shift_raw hD1 hSh A Bm Δs Δt lam hP hs ht hst).trans ?_
  have hsm : s₀ ≤ s := h₀.trans (min_le_left _ _)
  have h8 : (0 : ℝ) ≤ 8 * Cb := by positivity
  have h16 : (0 : ℝ) ≤ 16 * Cb := by positivity
  have hd := abs_nonneg (s - t)
  -- per-block bound with block-dependent sizes
  have per : ∀ J, Cb ^ J.card * blockNorm (Δs - Δt) J * logW (blockG A J s) * blockG A J s +
      Cb ^ J.card * blockNorm Δt J * logW (blockG A J (min s t)) *
        Real.sqrt (logW (blockG A J (min s t))) * blockG A J (min s t) * |s - t| ≤
      ((if J ⊆ S then εD else ED) * ω + (if J ⊆ S then ε else E) * (ω * Real.sqrt ω) * |s - t|) *
        ((16 * Cb) ^ J.card * blockG A J s₀) := fun J => by
    have hGs : blockG A J s ≤ blockG A J s₀ := blockG_anti A J hsm
    have hGm : blockG A J (min s t) ≤ blockG A J s₀ := blockG_anti A J h₀
    have hpow : (8 * Cb) ^ J.card ≤ (16 * Cb) ^ J.card :=
      pow_le_pow_left₀ h8 (by linarith) _
    have hG0 := blockG_nonneg A J s
    have hGm0 := blockG_nonneg A J (min s t)
    have a1 : Cb ^ J.card * blockNorm (Δs - Δt) J * logW (blockG A J s) * blockG A J s ≤
        (if J ⊆ S then εD else ED) * ω * ((16 * Cb) ^ J.card * blockG A J s₀) := by
      have hb : ∀ j ∈ J, ∀ l ∈ J, |(Δs - Δt) j l| ≤ (if J ⊆ S then εD else ED) := fun j hj l hl => by
        split_ifs with h
        · exact hDS j (h hj) l (h hl)
        · exact hD j l
      have h0 : 0 ≤ (if J ⊆ S then εD else ED) := by split_ifs <;> linarith
      refine (blkT1_le hCb h0 hω A (Δs - Δt) s J hb (hWs J)).trans ?_
      have : (8 * Cb) ^ J.card * blockG A J s ≤ (16 * Cb) ^ J.card * blockG A J s₀ :=
        mul_le_mul hpow hGs hG0 (by positivity)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have a2 : Cb ^ J.card * blockNorm Δt J * logW (blockG A J (min s t)) *
        Real.sqrt (logW (blockG A J (min s t))) * blockG A J (min s t) ≤
        (if J ⊆ S then ε else E) * (ω * Real.sqrt ω) * ((16 * Cb) ^ J.card * blockG A J s₀) := by
      have hb : ∀ j ∈ J, ∀ l ∈ J, |Δt j l| ≤ (if J ⊆ S then ε else E) := fun j hj l hl => by
        split_ifs with h
        · exact hTS j (h hj) l (h hl)
        · exact hT j l
      have h0 : 0 ≤ (if J ⊆ S then ε else E) := by split_ifs <;> linarith
      refine (blkTS_le hCb h0 hω A Δt (min s t) J hb (hWm0 J) (hWm J)).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGm (by positivity))
        (by positivity)
    have := mul_le_mul_of_nonneg_right a2 hd
    nlinarith
  refine (Finset.sum_le_sum fun J _ => per J).trans ?_
  -- split the block-dependent sizes
  have split : ∀ J : Finset (Fin p),
      ((if J ⊆ S then εD else ED) * ω + (if J ⊆ S then ε else E) * (ω * Real.sqrt ω) * |s - t|) *
        ((16 * Cb) ^ J.card * blockG A J s₀) ≤
      (εD * ω + ε * (ω * Real.sqrt ω) * |s - t|) * ((16 * Cb) ^ J.card * blockG A J s₀) +
        (if ¬ J ⊆ S then (ED * ω + E * (ω * Real.sqrt ω) * |s - t|) *
          ((16 * Cb) ^ J.card * blockG A J s₀) else 0) := fun J => by
    have hX : 0 ≤ (16 * Cb) ^ J.card * blockG A J s₀ :=
      mul_nonneg (pow_nonneg h16 _) (blockG_nonneg A J s₀)
    have hsω : 0 ≤ ω * Real.sqrt ω := mul_nonneg hω (Real.sqrt_nonneg _)
    by_cases h : J ⊆ S
    · rw [if_pos h, if_pos h, if_neg (not_not.mpr h)]; linarith
    · rw [if_neg h, if_neg h, if_pos h]
      have : 0 ≤ (εD * ω + ε * (ω * Real.sqrt ω) * |s - t|) := by positivity
      nlinarith
  refine (Finset.sum_le_sum fun J _ => split J).trans ?_
  rw [Finset.sum_add_distrib]
  unfold blockSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]

/-- Cubic coefficient mass of a lift with quadratic coefficients `s • R1`. -/
def mass3 {k n : ℕ} (Ar R1 : Fin k → Vec n) : ℝ := ∑ i, (∑ j, (|Ar j i| + |R1 j i|)) ^ 3

theorem mass3_nonneg {k n : ℕ} (Ar R1 : Fin k → Vec n) : 0 ≤ mass3 Ar R1 :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _

/-- **Named input ([18, Lemma D.4] + Hermite representation): threshold shift of the cubic
correction of a block** whose lift has quadratic coefficients `s • R1`. -/
def BlockD4EdgeShift (ν : ProbabilityMeasure ℝ) (κ K c₀ Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s t u₁ : ℝ), 0 ≤ s → 0 ≤ t → |s - t| ≤ 1 → s ≤ u₁ → t ≤ u₁ →
      ∀ (n : ℕ) (Ar R1 : Fin J.card → Vec n),
        blockDev A J (gvA ν Ar (s • R1)) (gvB ν (s • R1)) * logW (blockG A J (min s t)) ≤ c₀ →
        blockDev A J (gvA ν Ar (t • R1)) (gvB ν (t • R1)) * logW (blockG A J (min s t)) ≤ c₀ →
        |edgeCorr (gvA ν Ar (s • R1)) (gvB ν (s • R1)) (edgeκ ν) (fun _ => s) -
            edgeCorr (gvA ν Ar (t • R1)) (gvB ν (t • R1)) (edgeκ ν) (fun _ => t)| ≤
          Cb ^ J.card * (1 + u₁) ^ 3 * mass3 Ar R1 * logW (blockG A J (min s t)) ^ 2 *
            Real.sqrt (logW (blockG A J (min s t))) * blockG A J (min s t) * |s - t|

/-- **Named input ([18, Lemma D.4]): threshold shift of the higher-order corrections of a block.** -/
def BlockD4HighShift (ν : ProbabilityMeasure ℝ) (d : ℕ) (κ K c₀ Cb : ℝ) : Prop :=
  ∀ (p : ℕ) (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    ∀ (J : Finset (Fin p)) (s t u₁ : ℝ), 0 ≤ s → 0 ≤ t → |s - t| ≤ 1 → s ≤ u₁ → t ≤ u₁ →
      ∀ (n : ℕ) (Ar R1 : Fin J.card → Vec n),
        blockDev A J (gvA ν Ar (s • R1)) (gvB ν (s • R1)) * logW (blockG A J (min s t)) ≤ c₀ →
        blockDev A J (gvA ν Ar (t • R1)) (gvB ν (t • R1)) * logW (blockG A J (min s t)) ≤ c₀ →
        (1 + u₁) ^ 3 * mass3 Ar R1 * logW (blockG A J (min s t)) *
          Real.sqrt (logW (blockG A J (min s t))) ≤ c₀ →
        |highCorr ν d Ar (s • R1) (fun _ => s) - highCorr ν d Ar (t • R1) (fun _ => t)| ≤
          Cb ^ J.card * ((1 + u₁) ^ 3 * mass3 Ar R1) ^ 2 * logW (blockG A J (min s t)) ^ 3 *
            Real.sqrt (logW (blockG A J (min s t))) * blockG A J (min s t) * |s - t|

variable {n : ℕ}

/-- Quadratic lift coefficients per unit threshold. -/
def liftR1 {k : ℕ} (y : Rows n p) (e : Fin k → Fin p) : Fin k → Vec n :=
  fun l i => -(1 / 2) * liftA y e l i ^ 2

theorem liftR_smul {k : ℕ} (y : Rows n p) (e : Fin k → Fin p) (s : ℝ) :
    liftR y e s = s • liftR1 y e := by
  funext l i
  simp only [liftR1, Pi.smul_apply, smul_eq_mul]
  unfold liftR liftA
  rw [div_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  ring

/-- The per-block threshold-shift constant of the inner corrections. -/
def edgeShiftJ (Cb u₁ : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p) (s t : ℝ)
    (J : Finset (Fin p)) : ℝ :=
  Cb ^ J.card * (1 + u₁) ^ 3 * mass3 (liftA y (enumJ J)) (liftR1 y (enumJ J)) *
      logW (blockG A J (min s t)) ^ 2 * Real.sqrt (logW (blockG A J (min s t))) *
      blockG A J (min s t) +
    Cb ^ J.card * ((1 + u₁) ^ 3 * mass3 (liftA y (enumJ J)) (liftR1 y (enumJ J))) ^ 2 *
      logW (blockG A J (min s t)) ^ 3 * Real.sqrt (logW (blockG A J (min s t))) *
      blockG A J (min s t)

/-- **Edge part of the inner correction at two thresholds.** -/
theorem edge_shift_raw {ν : ProbabilityMeasure ℝ} {d : ℕ} {κ K c₀ Cb : ℝ}
    (hE : BlockD4EdgeShift ν κ K c₀ Cb) (hH : BlockD4HighShift ν d κ K c₀ Cb)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (hP : PopFactor κ K A Bm lam) (y : Rows n p)
    (S : Finset (Fin p)) (k : ℕ) {s t u₁ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : |s - t| ≤ 1)
    (hsu : s ≤ u₁) (htu : t ≤ u₁)
    (hblk : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      blockDev A J (gvA ν (liftA y (enumJ J)) (s • liftR1 y (enumJ J)))
          (gvB ν (s • liftR1 y (enumJ J))) * logW (blockG A J (min s t)) ≤ c₀ ∧
      blockDev A J (gvA ν (liftA y (enumJ J)) (t • liftR1 y (enumJ J)))
          (gvB ν (t • liftR1 y (enumJ J))) * logW (blockG A J (min s t)) ≤ c₀ ∧
      (1 + u₁) ^ 3 * mass3 (liftA y (enumJ J)) (liftR1 y (enumJ J)) *
          logW (blockG A J (min s t)) * Real.sqrt (logW (blockG A J (min s t))) ≤ c₀) :
    |corrSum S (edgeCJd ν d y s) k - corrSum S (edgeCJd ν d y t) k| ≤
      decErr S (fun J => edgeShiftJ Cb u₁ A y s t J * |s - t|) k := by
  refine (corrSum_sub_le S _ _ k).trans (decErr_le_of S _ _ k fun J hJS hJk => ?_)
  obtain ⟨b1, b2, b3⟩ := hblk J hJS hJk
  have h1 := hE p A Bm lam hP J s t u₁ hs ht hst hsu htu n _ _ b1 b2
  have h2 := hH p A Bm lam hP J s t u₁ hs ht hst hsu htu n _ _ b1 b2 b3
  have e : edgeCJd ν d y s J - edgeCJd ν d y t J =
      (edgeCorr (gvA ν (liftA y (enumJ J)) (s • liftR1 y (enumJ J)))
          (gvB ν (s • liftR1 y (enumJ J))) (edgeκ ν) (fun _ => s) -
        edgeCorr (gvA ν (liftA y (enumJ J)) (t • liftR1 y (enumJ J)))
          (gvB ν (t • liftR1 y (enumJ J))) (edgeκ ν) (fun _ => t)) +
      (highCorr ν d (liftA y (enumJ J)) (s • liftR1 y (enumJ J)) (fun _ => s) -
        highCorr ν d (liftA y (enumJ J)) (t • liftR1 y (enumJ J)) (fun _ => t)) := by
    unfold edgeCJd highCJ
    rw [edgeCJ_eq_gv, edgeCJ_eq_gv, liftR_smul, liftR_smul]; ring
  rw [e]
  refine (abs_add _ _).trans ?_
  unfold edgeShiftJ
  have := add_le_add h1 h2
  linarith

theorem amgm_cube (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ^ 2 ≤ (x ^ 3 + 2 * y ^ 3) / 3 := by
  nlinarith [sq_nonneg (x - y), mul_nonneg hx hy, mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]

/-- **Change of the lift covariance with the threshold.** -/
theorem liftCovG_shift (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s t : ℝ) (j l : Fin p) :
    liftCovG ν y s j l - liftCovG ν y t j l =
      (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (s - t) *
          ∑ i, (liftA y id j i * liftR1 y id l i + liftR1 y id j i * liftA y id l i) +
        ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (s ^ 2 - t ^ 2) *
          ∑ i, liftR1 y id j i * liftR1 y id l i := by
  unfold liftCovG liftCov
  rw [liftR_smul, liftR_smul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Entry bound of the threshold change through third and fourth column moments. -/
theorem liftCovG_shift_le (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s t : ℝ) (j l : Fin p)
    {A3 A4 : ℝ} (h3j : ∑ i, |liftA y id j i| ^ 3 ≤ A3) (h3l : ∑ i, |liftA y id l i| ^ 3 ≤ A3)
    (h4j : ∑ i, liftA y id j i ^ 4 ≤ A4) (h4l : ∑ i, liftA y id l i ^ 4 ≤ A4) :
    |liftCovG ν y s j l - liftCovG ν y t j l| ≤
      |s - t| * (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * A3 +
        |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (|s| + |t|) * A4 / 4) := by
  rw [liftCovG_shift]
  set a := liftA y id
  have hX : |∑ i, (a j i * liftR1 y id l i + liftR1 y id j i * a l i)| ≤ A3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ i, |a j i * liftR1 y id l i + liftR1 y id j i * a l i| ≤
        (|a j i| ^ 3 + |a l i| ^ 3) / 2 := fun i => by
      simp only [liftR1]
      have e1 := amgm_cube (|a j i|) (|a l i|) (abs_nonneg _) (abs_nonneg _)
      have e2 := amgm_cube (|a l i|) (|a j i|) (abs_nonneg _) (abs_nonneg _)
      have : |a j i * (-(1 / 2) * a l i ^ 2) + -(1 / 2) * a j i ^ 2 * a l i| ≤
          (|a j i| * |a l i| ^ 2 + |a l i| * |a j i| ^ 2) / 2 := by
        have := abs_add (a j i * (-(1 / 2) * a l i ^ 2)) (-(1 / 2) * a j i ^ 2 * a l i)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow,
          abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
        linarith
      linarith
    calc ∑ i, |a j i * liftR1 y id l i + liftR1 y id j i * a l i|
        ≤ ∑ i, (|a j i| ^ 3 + |a l i| ^ 3) / 2 := Finset.sum_le_sum fun i _ => pt i
      _ = ((∑ i, |a j i| ^ 3) + ∑ i, |a l i| ^ 3) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ A3 := by linarith
  have hY : |∑ i, liftR1 y id j i * liftR1 y id l i| ≤ A4 / 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ i, |liftR1 y id j i * liftR1 y id l i| ≤ (a j i ^ 4 + a l i ^ 4) / 8 := fun i => by
      simp only [liftR1]
      rw [show -(1 / 2) * a j i ^ 2 * (-(1 / 2) * a l i ^ 2) = (a j i ^ 2 * a l i ^ 2) / 4 by ring,
        abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (a j i ^ 2 - a l i ^ 2)]
    calc ∑ i, |liftR1 y id j i * liftR1 y id l i| ≤ ∑ i, (a j i ^ 4 + a l i ^ 4) / 8 :=
          Finset.sum_le_sum fun i _ => pt i
      _ = ((∑ i, a j i ^ 4) + ∑ i, a l i ^ 4) / 8 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ A4 / 4 := by linarith
  have hst2 : |s ^ 2 - t ^ 2| ≤ |s - t| * (|s| + |t|) := by
    rw [show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add _ _) (abs_nonneg _)
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 : |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s - t| *
      |∑ i, (a j i * liftR1 y id l i + liftR1 y id j i * a l i)| ≤
      |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * |s - t| * A3 :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have h2 : |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * |s ^ 2 - t ^ 2| *
      |∑ i, liftR1 y id j i * liftR1 y id l i| ≤
      |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (|s - t| * (|s| + |t|)) * (A4 / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hst2 (abs_nonneg _)) hY (abs_nonneg _) (by positivity)
  nlinarith [h1, h2]

theorem decErr_mul_right (S : Finset (Fin p)) (r : Finset (Fin p) → ℝ) (k : ℕ) (c : ℝ) :
    decErr S (fun J => r J * c) k = decErr S r k * c := by
  unfold decErr
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

/-- The threshold-Lipschitz constant of the inner correction. -/
def innerShiftL (ν : ProbabilityMeasure ℝ) (Cb u₁ ω ε E A3 A4 s₀ : ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p) (S : Finset (Fin p)) (k : ℕ) (s t : ℝ) : ℝ :=
  ((|∫ w, w ^ 3 ∂(ν : Measure ℝ)| * A3 +
      |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (2 * u₁) * A4 / 4) * ω + ε * (ω * Real.sqrt ω)) *
      blockSum A s₀ (16 * Cb) (univ : Finset (Fin p)).powerset +
    ((|∫ w, w ^ 3 ∂(ν : Measure ℝ)| + |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (2 * u₁) / 4) * ω +
        E * (ω * Real.sqrt ω)) *
      blockSum A s₀ (16 * Cb) ((univ : Finset (Fin p)).powerset.filter (fun J => ¬ J ⊆ S)) +
    decErr S (edgeShiftJ Cb u₁ A y s t) k

/-- **Threshold-Lipschitz bound of the inner correction** (the `hC` field of `LinConsts`). -/
theorem innerCdG_shift {ν : ProbabilityMeasure ℝ} {d : ℕ} {κ K c₀ Cb : ℝ}
    (hD1 : BlockD4First κ K Cb) (hSh : BlockD4Shift κ K Cb) (hE : BlockD4EdgeShift ν κ K c₀ Cb)
    (hH : BlockD4HighShift ν d κ K c₀ Cb) (hCb : 0 ≤ Cb) {m : ℕ}
    (A B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ) (hP : PopFactor κ K A B₀ lam)
    (y : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (k : ℕ)
    {s t s₀ u₁ ε E A3 A4 ω : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : |s - t| ≤ 1)
    (h₀ : s₀ ≤ min s t) (hsu : s ≤ u₁) (htu : t ≤ u₁)
    (hε : 0 ≤ ε) (hεE : ε ≤ E) (hω : 0 ≤ ω) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    (hA3E : A3 ≤ 1) (hA4E : A4 ≤ 1)
    (h3 : ∀ j ∈ c y, ∑ i, |liftA y id j i| ^ 3 ≤ A3) (h4 : ∀ j ∈ c y, ∑ i, liftA y id j i ^ 4 ≤ A4)
    (h3a : ∀ j, ∑ i, |liftA y id j i| ^ 3 ≤ 1) (h4a : ∀ j, ∑ i, liftA y id j i ^ 4 ≤ 1)
    (hTS : ∀ j ∈ c y, ∀ l ∈ c y, |liftDelta ν y A t j l| ≤ ε) (hT : ∀ j l, |liftDelta ν y A t j l| ≤ E)
    (hWs : ∀ J, logW (blockG A J s) ≤ ω * (1 + J.card))
    (hWm0 : ∀ J, 0 ≤ logW (blockG A J (min s t)))
    (hWm : ∀ J, logW (blockG A J (min s t)) ≤ ω * (1 + J.card))
    (hblk : ∀ J, J ⊆ c y → J.card ≤ k + 1 →
      blockDev A J (gvA ν (liftA y (enumJ J)) (s • liftR1 y (enumJ J)))
          (gvB ν (s • liftR1 y (enumJ J))) * logW (blockG A J (min s t)) ≤ c₀ ∧
      blockDev A J (gvA ν (liftA y (enumJ J)) (t • liftR1 y (enumJ J)))
          (gvB ν (t • liftR1 y (enumJ J))) * logW (blockG A J (min s t)) ≤ c₀ ∧
      (1 + u₁) ^ 3 * mass3 (liftA y (enumJ J)) (liftR1 y (enumJ J)) *
          logW (blockG A J (min s t)) * Real.sqrt (logW (blockG A J (min s t))) ≤ c₀) :
    |innerCdG ν d y c lam k B₀ (liftDelta ν y A) s - innerCdG ν d y c lam k B₀ (liftDelta ν y A) t| ≤
      innerShiftL ν Cb u₁ ω ε E A3 A4 s₀ A y (c y) k s t * |s - t| := by
  have hss : |s| + |t| ≤ 2 * u₁ := by
    rw [abs_of_nonneg hs, abs_of_nonneg ht]; linarith
  have hd := abs_nonneg (s - t)
  set m3 := |∫ w, w ^ 3 ∂(ν : Measure ℝ)|
  set m4 := |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1|
  have hm3 : 0 ≤ m3 := abs_nonneg _
  have hm4 : 0 ≤ m4 := abs_nonneg _
  have hDiff : ∀ j l, (liftDelta ν y A s - liftDelta ν y A t) j l =
      liftCovG ν y s j l - liftCovG ν y t j l := fun j l => by
    simp only [Matrix.sub_apply, liftDelta]; ring
  have hDS : ∀ j ∈ c y, ∀ l ∈ c y, |(liftDelta ν y A s - liftDelta ν y A t) j l| ≤
      |s - t| * (m3 * A3 + m4 * (2 * u₁) * A4 / 4) := fun j hj l hl => by
    rw [hDiff]
    refine (liftCovG_shift_le ν y s t j l (h3 j hj) (h3 l hl) (h4 j hj) (h4 l hl)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hd
    have := mul_le_mul_of_nonneg_left hss hm4
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hA4) (by norm_num)
  have hDa : ∀ j l, |(liftDelta ν y A s - liftDelta ν y A t) j l| ≤
      |s - t| * (m3 + m4 * (2 * u₁) / 4) := fun j l => by
    rw [hDiff]
    refine (liftCovG_shift_le ν y s t j l (h3a j) (h3a l) (h4a j) (h4a l)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hd
    have := mul_le_mul_of_nonneg_left hss hm4
    nlinarith
  have hu0 : 0 ≤ u₁ := hs.trans hsu
  have hεD0 : 0 ≤ |s - t| * (m3 * A3 + m4 * (2 * u₁) * A4 / 4) := by positivity
  have hεDE : |s - t| * (m3 * A3 + m4 * (2 * u₁) * A4 / 4) ≤ |s - t| * (m3 + m4 * (2 * u₁) / 4) := by
    refine mul_le_mul_of_nonneg_left ?_ hd
    have a1 : m3 * A3 ≤ m3 := by nlinarith
    have a2 : m4 * (2 * u₁) * A4 / 4 ≤ m4 * (2 * u₁) / 4 := by
      have : 0 ≤ m4 * (2 * u₁) := by positivity
      nlinarith
    linarith
  have hHs := hess_shift_explicit hD1 hSh hCb A B₀ (liftDelta ν y A s) (liftDelta ν y A t) lam hP
    hs ht hst h₀ (c y) hεD0 hεDE hε hεE hω hDS hDa hTS hT hWs hWm0 hWm
  have hEd := edge_shift_raw hE hH A B₀ lam hP y (c y) k hs ht hst hsu htu hblk
  rw [decErr_mul_right] at hEd
  unfold innerCdG
  have e : (∑ j, ∑ l, liftDelta ν y A s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
        corrSum (c y) (edgeCJd ν d y s) k -
      ((∑ j, ∑ l, liftDelta ν y A t j l * hessE lam (-(t • ones (m + 1))) B₀ j l) / 2 +
        corrSum (c y) (edgeCJd ν d y t) k) =
      ((∑ j, ∑ l, liftDelta ν y A s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 -
        (∑ j, ∑ l, liftDelta ν y A t j l * hessE lam (-(t • ones (m + 1))) B₀ j l) / 2) +
      (corrSum (c y) (edgeCJd ν d y s) k - corrSum (c y) (edgeCJd ν d y t) k) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  unfold innerShiftL
  have := add_le_add hHs hEd
  refine this.trans (le_of_eq ?_)
  ring

end Section811
end OrdinaryWildThreeHalves
