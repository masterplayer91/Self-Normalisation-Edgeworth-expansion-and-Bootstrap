/-
  The retained error `RetainedLinHyp.err` split into its explicit pieces: the strip at the maximum
  level (`stripMax`, bounded by `stripMax_gauss`), the per-intersection sieve error (`exactErrD`,
  bounded by `exactErrD_le`), deleted columns, the interpolation term, the Lipschitz and density
  terms, and the linear-width pieces (`innerLinW`, the higher-order fluctuation and Bonferroni tail).
-/
import SelfNormalized.Section814Retained
import SelfNormalized.Section814ErrBounds
import SelfNormalized.Section814TiltStrip

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- **The retained error in explicit pieces.** -/
theorem RetainedLinHyp.err_le {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam c κE κH : ℝ}
    (H : RetainedLinHyp ν d x w s t k A B₀ κX κY lam c κE κH) :
    H.err ≤
      ((stripMax ν (resample x w) s (keepColumns c (resample x w)) +
          exactErrD ν d (resample x w) s (keepColumns c (resample x w)) k H.A' H.Elift) +
        (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation H.A' g j}) + H.Bd / 2) +
      H.L * |s - t| +
      H.K * (|s - t| + |innerCd ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t) *
        (|innerCd ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t) +
      (|gt lam B₀ t| + H.K * H.R) *
        (innerLinW ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
          (|highFull ν d (resample x w) t (keepColumns c (resample x w)) - κH| +
            highTail ν d (resample x w) t (keepColumns c (resample x w)) k) / gt lam B₀ t) := by
  unfold RetainedLinHyp.err
  have h1 := exactErr2_le_D ν d (resample x w) s (keepColumns c (resample x w)) k H.A' H.Elift
  have h2 := innerLinWd_le ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
    (gt lam B₀ t) H.hf w
  have hc : 0 ≤ |gt lam B₀ t| + H.K * H.R := by
    have hR : 0 ≤ H.R := (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) H.hf.le)).trans H.hR
    have := H.hK; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- **Strip of one column at explicit parameters.** With `M ≥ max aᵢ²`, `A₃ = Σ|aᵢ|³`,
`A₄ = Σaᵢ⁴`, `A₁ = 2eB(B²+1)`, `A₂ = (B²+1)²`, the tail parameter `λ = η/(4A₂A₄)` and the far-tail
parameter `λ' = 1/(2A₂M)`, the strip costs `e^{-s²/2}` times
`e^{s²(η/2+η²/2) + s³B³A₃}·e^{1/2}(sη²/(2√(2c)) + floor) + 2 exp(-η²/(16A₂A₄) + 2s⁴A₂A₄ + s³(A₁+B³)A₃)`,
plus `2 exp(-1/(4A₂M))`. The mean shift of `Q` under the tilt forces `η ≥ 4 s A₁ A₃`. -/
theorem stripSet_rate {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (j : Fin p) (hn : 0 < n) (hD : 0 < ∑ i, dev y i j ^ 2)
    {c u₁ T₀ Ξ η M : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M) (hA4 : 0 < ∑ i, colA y j i ^ 4)
    (hMa : ∀ i, colA y j i ^ 2 ≤ M)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |s * colA y j i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * colA y j i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |colA y j i|)
    (hτB : ∀ i, |s * colA y j i| * B ≤ 1)
    (hshift : 4 * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |colA y j i| ^ 3 ≤ η)
    (hμ : (s * s + η / (4 * ((B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4))) * M * (B ^ 2 + 1) ≤ 1) :
    (sample ν n).real (stripSet y s j) ≤
      Real.exp (-(s ^ 2 / 2)) *
        (Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * ∑ i, |colA y j i| ^ 3) *
            (Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) +
              Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) +
          2 * Real.exp (-(η ^ 2 / (16 * ((B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4))) +
            2 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4) +
            s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1) + B ^ 3) * ∑ i, |colA y j i| ^ 3)) +
      2 * Real.exp (-(1 / (4 * ((B ^ 2 + 1) ^ 2 * M)))) := by
  set a := colA y j
  set A₂ := (B ^ 2 + 1) ^ 2 with hA₂
  set A₁ := 2 * Real.exp 1 * B * (B ^ 2 + 1) with hA₁
  set A3 := ∑ i, |a i| ^ 3
  set A4 := ∑ i, a i ^ 4
  have hA₂p : 0 < A₂ := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA3 : 0 ≤ A3 := sum_nonneg fun i _ => by positivity
  have hS := colA_sq_sum y j hD
  have hA4M : A4 ≤ M := by
    calc A4 = ∑ i, a i ^ 2 * a i ^ 2 := sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, M * a i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hMa i) (sq_nonneg _)
      _ = M := by rw [← mul_sum]; simp only [a]; rw [hS, mul_one]
  set lam := η / (4 * (A₂ * A4)) with hlamd
  set lam' := 1 / (2 * (A₂ * M)) with hlam'd
  have hlam : 0 ≤ lam := by positivity
  have hlam' : 0 ≤ lam' := by positivity
  have hμB : ∀ i, |(s * s + lam) * a i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun i => by
    rw [abs_of_nonneg (by positivity)]
    calc (s * s + lam) * a i ^ 2 * (B ^ 2 + 1) ≤ (s * s + lam) * M * (B ^ 2 + 1) := by
          gcongr; exact hMa i
      _ ≤ 1 := hμ
  have hlB : ∀ i, |lam' * a i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun i => by
    rw [abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ B ^ 2 + 1 := by nlinarith [sq_nonneg B]
    calc lam' * a i ^ 2 * (B ^ 2 + 1) ≤ lam' * M * (B ^ 2 + 1) := by gcongr; exact hMa i
      _ = 1 / (2 * (B ^ 2 + 1)) := by simp only [lam', A₂]; field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h := stripSet_gauss ν weights hB y s j hn hD hc hu₁ hs hη hη1 hlam hlam' hdampT hθa ha Is hI
    hτB hμB hlB
  refine h.trans ?_
  -- tail exponent
  have tail : -(lam * η) + (s * s + lam) ^ 2 * A₂ * A4 + (s * s + lam) * s * A₁ * A3 +
      s ^ 3 * B ^ 3 * A3 ≤
      -(η ^ 2 / (16 * (A₂ * A4))) + 2 * s ^ 4 * (A₂ * A4) + s ^ 3 * (A₁ + B ^ 3) * A3 := by
    have hA4p : 0 < A4 := hA4
    have hP : 0 < A₂ * A4 := mul_pos hA₂p hA4p
    have hsq : (s * s + lam) ^ 2 ≤ 2 * (s * s) ^ 2 + 2 * lam ^ 2 := by
      nlinarith only [sq_nonneg (s * s - lam)]
    have hl2 : lam ^ 2 * (A₂ * A4) = lam * η / 4 := by
      rw [hlamd]; field_simp; ring
    have e2 : η ^ 2 / (16 * (A₂ * A4)) = lam * η / 4 := by
      rw [hlamd]; field_simp; ring
    have h4 : s * A₁ * A3 ≤ η / 4 := by linarith only [hshift]
    have hshift' : lam * s * A₁ * A3 ≤ lam * η / 4 := by
      have := mul_le_mul_of_nonneg_left h4 hlam
      calc lam * s * A₁ * A3 = lam * (s * A₁ * A3) := by ring
        _ ≤ lam * (η / 4) := this
        _ = lam * η / 4 := by ring
    have e1 : (s * s + lam) ^ 2 * A₂ * A4 ≤ 2 * s ^ 4 * (A₂ * A4) + lam * η / 2 := by
      have := mul_le_mul_of_nonneg_right hsq hP.le
      calc (s * s + lam) ^ 2 * A₂ * A4 = (s * s + lam) ^ 2 * (A₂ * A4) := by ring
        _ ≤ (2 * (s * s) ^ 2 + 2 * lam ^ 2) * (A₂ * A4) := this
        _ = 2 * s ^ 4 * (A₂ * A4) + 2 * (lam ^ 2 * (A₂ * A4)) := by ring
        _ = _ := by rw [hl2]; ring
    have e3 : (s * s + lam) * s * A₁ * A3 = s ^ 3 * A₁ * A3 + lam * s * A₁ * A3 := by ring
    have e4 : s ^ 3 * (A₁ + B ^ 3) * A3 = s ^ 3 * A₁ * A3 + s ^ 3 * B ^ 3 * A3 := by ring
    linarith only [e1, e2, e3, e4, hshift']
  have far : -lam' + lam' ^ 2 * A₂ * A4 ≤ -(1 / (4 * (A₂ * M))) := by
    have : lam' ^ 2 * A₂ * A4 ≤ lam' ^ 2 * A₂ * M := by gcongr
    have e : lam' ^ 2 * A₂ * M = 1 / (4 * (A₂ * M)) := by simp only [lam']; field_simp; ring
    have e' : lam' = 2 * (1 / (4 * (A₂ * M))) := by simp only [lam']; field_simp; ring
    linarith
  have t2 := Real.exp_le_exp.mpr tail
  have t3 := Real.exp_le_exp.mpr far
  have hE := Real.exp_pos (-(s ^ 2 / 2))
  simp only [A₂, A₁] at t2 t3
  gcongr

theorem colA_cube_le {p : ℕ} (y : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2) {M : ℝ}
    (hMa : ∀ i, colA y j i ^ 2 ≤ M) : ∑ i, |colA y j i| ^ 3 ≤ Real.sqrt M := by
  have hS := colA_sq_sum y j hD
  have ha : ∀ i, |colA y j i| ≤ Real.sqrt M := fun i => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hMa i)
  calc ∑ i, |colA y j i| ^ 3 = ∑ i, |colA y j i| * colA y j i ^ 2 :=
        sum_congr rfl fun i _ => by rw [pow_succ', sq_abs]
    _ ≤ ∑ i, Real.sqrt M * colA y j i ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
    _ = Real.sqrt M := by rw [← mul_sum, hS, mul_one]

theorem colA_quart_le {p : ℕ} (y : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2) {M : ℝ}
    (hMa : ∀ i, colA y j i ^ 2 ≤ M) : ∑ i, colA y j i ^ 4 ≤ M := by
  have hS := colA_sq_sum y j hD
  calc ∑ i, colA y j i ^ 4 = ∑ i, colA y j i ^ 2 * colA y j i ^ 2 := sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, M * colA y j i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hMa i) (sq_nonneg _)
    _ = M := by rw [← mul_sum, hS, mul_one]

/-- **The strip at the maximum level, uniform in the coordinates.** With `M ≥ max_{j∈S,i} a_{ij}²`,
`m₄ ≤ Σᵢ a_{ij}⁴` and at least `I` moderate rows per column. -/
theorem stripMax_rate {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    {c u₁ T₀ Ξ η M m₄ : ℝ} {I : ℕ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M) (hm₄ : 0 < m₄)
    (hMa : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M) (hA4 : ∀ j ∈ S, m₄ ≤ ∑ i, colA y j i ^ 4)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hT₀ : s * Real.sqrt M ≤ T₀) (hΞ : Ξ ^ 2 * M ≤ u₁ ^ 2)
    (Is : Fin p → Finset (Fin n)) (hI : ∀ j ∈ S, ∀ i ∈ Is j, u₁ ≤ Ξ * |colA y j i|)
    (hIc : ∀ j ∈ S, I ≤ (Is j).card)
    (hτB : s * Real.sqrt M * B ≤ 1)
    (hshift : 4 * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * Real.sqrt M ≤ η)
    (hμ : (s * s + η / (4 * ((B ^ 2 + 1) ^ 2 * m₄))) * M * (B ^ 2 + 1) ≤ 1) :
    stripMax ν y s S ≤ S.card *
      (Real.exp (-(s ^ 2 / 2)) *
        (Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * Real.sqrt M) *
            (Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) +
              Real.exp (-(c * u₁ ^ 2)) ^ I)) +
          2 * Real.exp (-(η ^ 2 / (16 * ((B ^ 2 + 1) ^ 2 * M))) +
            2 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * M) +
            s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1) + B ^ 3) * Real.sqrt M)) +
      2 * Real.exp (-(1 / (4 * ((B ^ 2 + 1) ^ 2 * M))))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  have hD' := hD j
  have hMj := hMa j hj
  have h3 := colA_cube_le y j hD' hMj
  have h4 := colA_quart_le y j hD' hMj
  have h4l := hA4 j hj
  have hA4p : 0 < ∑ i, colA y j i ^ 4 := hm₄.trans_le h4l
  have habs : ∀ i, |colA y j i| ≤ Real.sqrt M := fun i => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hMj i)
  have hsa : ∀ i, |s * colA y j i| ≤ s * Real.sqrt M := fun i => by
    rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left (habs i) hs.le
  have hA₁0 : 0 ≤ 2 * Real.exp 1 * B * (B ^ 2 + 1) := by positivity
  have hP : 0 < (B ^ 2 + 1) ^ 2 := by positivity
  have hr := stripSet_rate ν weights hB y s j hn hD' (η := η) (M := M) hc hu₁ hs hη hη1 hM hA4p
    hMj hdampT (fun i => (hsa i).trans hT₀)
    (fun i => (mul_le_mul_of_nonneg_left (hMj i) (sq_nonneg Ξ)).trans hΞ) (Is j) (hI j hj)
    (fun i => (mul_le_mul_of_nonneg_right (hsa i) hB).trans hτB)
    ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans hshift)
    (by
      refine le_trans ?_ hμ
      gcongr)
  refine hr.trans ?_
  have hρ : Real.exp (-(c * u₁ ^ 2)) ^ (Is j).card ≤ Real.exp (-(c * u₁ ^ 2)) ^ I :=
    pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by have := mul_pos hc (pow_pos hu₁ 2); linarith)) (hIc j hj)
  gcongr

/-- `Σ aᵢ⁴ ≥ 1/n` for a unit vector. -/
theorem colA_quart_ge {p : ℕ} (y : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2)
    (hn : 0 < n) : 1 / (n : ℝ) ≤ ∑ i, colA y j i ^ 4 := by
  have hS := colA_sq_sum y j hD
  have h1 : (∑ i, colA y j i ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i, colA y j i ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => colA y j i ^ 2)
    simp only [card_univ, Fintype.card_fin] at this
    calc (∑ i, colA y j i ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i, (colA y j i ^ 2) ^ 2 := by exact_mod_cast this
      _ = _ := by congr 1; exact sum_congr rfl fun i _ => by ring
  rw [hS, one_pow] at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']; linarith

/-- **Lift coefficients of a resampled column.** With `|wᵢ| ≤ B`, `d_{ij}² ≤ dmax` and
`Σᵢ dev(resample x w)_{ij}² ≥ D₀`, every squared coefficient is at most `4B²dmax/D₀`. -/
theorem colA_resample_sq_le {p : ℕ} (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    {B dmax D₀ : ℝ} (hw : ∀ i, |w i| ≤ B) (hdmax : ∀ i, dev x i j ^ 2 ≤ dmax)
    (hD₀ : 0 < D₀) (hden : D₀ ≤ ∑ i, dev (resample x w) i j ^ 2) (i : Fin n) :
    colA (resample x w) j i ^ 2 ≤ 4 * B ^ 2 * dmax / D₀ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw i)
  have hd : ∀ k, |dev x k j| ≤ Real.sqrt dmax := fun k => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hdmax k)
  have hr : ∀ k, resample x w k j = w k * dev x k j := fun k => rfl
  have hterm : ∀ k, |w k * dev x k j| ≤ B * Real.sqrt dmax := fun k => by
    rw [abs_mul]; exact mul_le_mul (hw k) (hd k) (abs_nonneg _) hB
  have hmean : |(∑ k, resample x w k j) / n| ≤ B * Real.sqrt dmax := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ k, resample x w k j| ≤ ∑ k, |resample x w k j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, B * Real.sqrt dmax := sum_le_sum fun k _ => by rw [hr]; exact hterm k
      _ = B * Real.sqrt dmax * n := by simp [mul_comm]
  have hdev : |dev (resample x w) i j| ≤ 2 * (B * Real.sqrt dmax) := by
    unfold dev
    calc |resample x w i j - (∑ k, resample x w k j) / n| ≤
        |resample x w i j| + |(∑ k, resample x w k j) / n| := abs_sub _ _
      _ ≤ B * Real.sqrt dmax + B * Real.sqrt dmax := add_le_add (by rw [hr]; exact hterm i) hmean
      _ = _ := by ring
  have hsq : dev (resample x w) i j ^ 2 ≤ 4 * B ^ 2 * dmax := by
    have h0 : 0 ≤ dmax := (sq_nonneg _).trans (hdmax i)
    calc dev (resample x w) i j ^ 2 = |dev (resample x w) i j| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (B * Real.sqrt dmax)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdev 2
      _ = 4 * B ^ 2 * dmax := by rw [mul_pow, mul_pow, Real.sq_sqrt h0]; ring
  have hDp : 0 < ∑ k, dev (resample x w) k j ^ 2 := hD₀.trans_le hden
  unfold colA
  rw [div_pow, Real.sq_sqrt hDp.le]
  calc dev (resample x w) i j ^ 2 / ∑ k, dev (resample x w) k j ^ 2 ≤
      4 * B ^ 2 * dmax / ∑ k, dev (resample x w) k j ^ 2 :=
        div_le_div_of_nonneg_right hsq hDp.le
    _ ≤ 4 * B ^ 2 * dmax / D₀ := by
        apply div_le_div_of_nonneg_left _ hD₀ hden
        have h0 : 0 ≤ dmax := (sq_nonneg _).trans (hdmax i)
        positivity

theorem sum_centered_sq (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i, (v i - (∑ k, v k) / n) ^ 2 = ∑ i, v i ^ 2 - (∑ k, v k) ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, ← mul_sum]
  field_simp; ring

/-- **Column norm of a resampled column** in lift coordinates: with `a = colA x j`,
`Σᵢ dev(resample x w)_{ij}² = D_j (1 + Q) - D_j (Σ aᵢwᵢ)²/n`. -/
theorem sum_dev_resample {p : ℕ} (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev x i j ^ 2) :
    ∑ i, dev (resample x w) i j ^ 2 = (∑ i, dev x i j ^ 2) * (1 + quadQ (colA x j) w) -
      (∑ i, dev x i j ^ 2) * linW (colA x j) w ^ 2 / n := by
  have hr : ∀ i, resample x w i j = w i * dev x i j := fun i => rfl
  have e : ∀ i, dev (resample x w) i j = w i * dev x i j - (∑ k, w k * dev x k j) / n := fun i => by
    unfold dev; rfl
  simp only [e]
  rw [sum_centered_sq hn]
  have hq : quadQ (colA x j) w = (∑ i, (w i * dev x i j) ^ 2) / (∑ i, dev x i j ^ 2) - 1 := by
    unfold quadQ colA
    simp only [div_pow, Real.sq_sqrt hD.le]
    calc ∑ i, dev x i j ^ 2 / (∑ k, dev x k j ^ 2) * (w i ^ 2 - 1) =
        ∑ i, ((w i * dev x i j) ^ 2 / (∑ k, dev x k j ^ 2) - dev x i j ^ 2 / (∑ k, dev x k j ^ 2)) :=
          sum_congr rfl fun i _ => by field_simp; ring
      _ = _ := by rw [sum_sub_distrib, ← sum_div, ← sum_div, div_self hD.ne']
  have hl : linW (colA x j) w = (∑ k, w k * dev x k j) / Real.sqrt (∑ i, dev x i j ^ 2) := by
    unfold linW colA
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [hq, hl, div_pow, Real.sq_sqrt hD.le]
  field_simp

/-- Exponential tail of `|Q|` at level `h`. -/
theorem quad_tail_h (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {lam h : ℝ} (hlam : 0 ≤ lam) :
    (sample ν n).real {w | h < |quadQ a w|} ≤ Real.exp (-(lam * h)) *
      ((∫ w, Real.exp (0 * linW a w + lam * quadQ a w) ∂sample ν n) +
        ∫ w, Real.exp (0 * linW a w + (-lam) * quadQ a w) ∂sample ν n) := by
  set E := {w : Vec n | h < |quadQ a w|}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (quadQ_measurable a).abs
  set G : Vec n → ℝ := fun w => Real.exp (-(lam * h)) *
    (Real.exp (0 * linW a w + lam * quadQ a w) + Real.exp (0 * linW a w + (-lam) * quadQ a w))
  have iG : Integrable G (sample ν n) :=
    ((quad_mgf_integrable ν weights 0 lam a).add
      (quad_mgf_integrable ν weights 0 (-lam) a)).const_mul _
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ G w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have hw' : h < |quadQ a w| := hw
      have habs : Real.exp (lam * |quadQ a w|) ≤
          Real.exp (0 * linW a w + lam * quadQ a w) +
            Real.exp (0 * linW a w + (-lam) * quadQ a w) := by
        simp only [zero_mul, zero_add]
        rcases abs_cases (quadQ a w) with ⟨hq, _⟩ | ⟨hq, _⟩
        · rw [hq]; linarith [Real.exp_pos ((-lam) * quadQ a w)]
        · rw [hq, show lam * -quadQ a w = (-lam) * quadQ a w by ring]
          linarith [Real.exp_pos (lam * quadQ a w)]
      have key : 0 ≤ -(lam * h) + lam * |quadQ a w| := by nlinarith
      calc (1 : ℝ) ≤ Real.exp (-(lam * h) + lam * |quadQ a w|) := Real.one_le_exp key
        _ = Real.exp (-(lam * h)) * Real.exp (lam * |quadQ a w|) := Real.exp_add _ _
        _ ≤ G w := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    · rw [Set.indicator_of_not_mem hw]; simp only [G]; positivity
  have hind : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) iG hpt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_mul_left, integral_add (quad_mgf_integrable ν weights 0 lam a)
    (quad_mgf_integrable ν weights 0 (-lam) a)]

/-- Exponential tail of `|Σ aᵢwᵢ|` at level `r`. -/
theorem lin_tail (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {θ r : ℝ} (hθ : 0 ≤ θ) :
    (sample ν n).real {w | r < |linW a w|} ≤ Real.exp (-(θ * r)) *
      ((∏ i, tiltNorm ν (θ * a i)) + ∏ i, tiltNorm ν (-θ * a i)) := by
  set E := {w : Vec n | r < |linW a w|}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (linW_measurable a).abs
  set G : Vec n → ℝ := fun w => Real.exp (-(θ * r)) *
    (Real.exp (θ * linW a w) + Real.exp (-θ * linW a w))
  have iG : Integrable G (sample ν n) :=
    ((exp_linW_integrable ν weights θ a).add (exp_linW_integrable ν weights (-θ) a)).const_mul _
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ G w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have hw' : r < |linW a w| := hw
      have habs : Real.exp (θ * |linW a w|) ≤
          Real.exp (θ * linW a w) + Real.exp (-θ * linW a w) := by
        rcases abs_cases (linW a w) with ⟨hq, _⟩ | ⟨hq, _⟩
        · rw [hq]; linarith [Real.exp_pos (-θ * linW a w)]
        · rw [hq, show θ * -linW a w = -θ * linW a w by ring]
          linarith [Real.exp_pos (θ * linW a w)]
      have key : 0 ≤ -(θ * r) + θ * |linW a w| := by nlinarith
      calc (1 : ℝ) ≤ Real.exp (-(θ * r) + θ * |linW a w|) := Real.one_le_exp key
        _ = Real.exp (-(θ * r)) * Real.exp (θ * |linW a w|) := Real.exp_add _ _
        _ ≤ G w := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    · rw [Set.indicator_of_not_mem hw]; simp only [G]; positivity
  have hind : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) iG hpt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_mul_left, integral_add (exp_linW_integrable ν weights θ a)
    (exp_linW_integrable ν weights (-θ) a), exp_linW_integral, exp_linW_integral]

/-- **The resampled column norm stays above a quarter**, off two exponential tails. -/
theorem resample_norm_good {p : ℕ} (x : Rows n p) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev x i j ^ 2) (w : Vec n)
    (hQ : |quadQ (colA x j) w| ≤ 1 / 2) (hL : |linW (colA x j) w| ≤ Real.sqrt n / 2) :
    (∑ i, dev x i j ^ 2) / 4 ≤ ∑ i, dev (resample x w) i j ^ 2 := by
  rw [sum_dev_resample x w j hn hD]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL2 : linW (colA x j) w ^ 2 ≤ n / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hL 2
    rw [sq_abs, div_pow, Real.sq_sqrt hn'.le] at this; linarith
  have hq := (abs_le.mp hQ).1
  have h1 : (∑ i, dev x i j ^ 2) * linW (colA x j) w ^ 2 / n ≤ (∑ i, dev x i j ^ 2) / 4 := by
    rw [div_le_iff₀ hn']
    nlinarith
  nlinarith

/-- **Bad weights for one column**, explicitly. With `M ≥ max colA(x)²` and `B√M ≤ 1`. -/
theorem col_bad_le {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (x : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev x i j ^ 2) {M : ℝ} (hM : 0 < M)
    (hMa : ∀ i, colA x j i ^ 2 ≤ M) (hBM : B * Real.sqrt M ≤ 1) :
    (sample ν n).real {w | 1 / 2 < |quadQ (colA x j) w|} +
        (sample ν n).real {w | Real.sqrt n / 2 < |linW (colA x j) w|} ≤
      2 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) +
        2 * Real.exp (1 / 2 + B ^ 3 * Real.sqrt M - Real.sqrt n / 2) := by
  set a := colA x j
  set A₂ := (B ^ 2 + 1) ^ 2
  have hA₂ : 0 < A₂ := by positivity
  have h4 := colA_quart_le x j hD hMa
  have h3 := colA_cube_le x j hD hMa
  have hS := colA_sq_sum x j hD
  set lam := 1 / (4 * (A₂ * M))
  have hlam : 0 ≤ lam := by positivity
  have hB1 : 1 ≤ B ^ 2 + 1 := by nlinarith [sq_nonneg B]
  have hlB : ∀ i, |lam * a i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun i => by
    rw [abs_of_nonneg (by positivity)]
    calc lam * a i ^ 2 * (B ^ 2 + 1) ≤ lam * M * (B ^ 2 + 1) := by gcongr; exact hMa i
      _ = 1 / (4 * (B ^ 2 + 1)) := by simp only [lam, A₂]; field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have q1 := quad_tail_h ν weights a (h := 1 / 2) hlam
  have f1 := quad_mgf_le ν weights hB 0 lam a (fun i => by simp) hlB
  have f2 := quad_mgf_le ν weights hB 0 (-lam) a (fun i => by simp) (fun i => by
    rw [neg_mul, abs_neg]; exact hlB i)
  simp only [zero_mul, tiltNorm_zero, prod_const_one, one_mul, abs_zero, mul_zero, add_zero,
    neg_sq] at f1 f2
  simp only [zero_mul, zero_add] at q1 f1 f2
  have hexp : -(lam * (1 / 2)) + lam ^ 2 * A₂ * ∑ i, a i ^ 4 ≤ -(1 / (16 * (A₂ * M))) := by
    have : lam ^ 2 * A₂ * ∑ i, a i ^ 4 ≤ lam ^ 2 * A₂ * M := by gcongr
    have e : lam ^ 2 * A₂ * M = 1 / (16 * (A₂ * M)) := by simp only [lam]; field_simp; ring
    have e' : lam * (1 / 2) = 2 * (1 / (16 * (A₂ * M))) := by simp only [lam]; field_simp; ring
    linarith
  have qb : (sample ν n).real {w | 1 / 2 < |quadQ a w|} ≤
      2 * Real.exp (-(1 / (16 * (A₂ * M)))) := by
    refine q1.trans ?_
    calc Real.exp (-(lam * (1 / 2))) * ((∫ w, Real.exp (lam * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (-lam * quadQ a w) ∂sample ν n) ≤
        Real.exp (-(lam * (1 / 2))) * (2 * Real.exp (lam ^ 2 * A₂ * ∑ i, a i ^ 4)) := by
          gcongr
          simp only [A₂]; linarith [f1, f2]
      _ = 2 * Real.exp (-(lam * (1 / 2)) + lam ^ 2 * A₂ * ∑ i, a i ^ 4) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
  -- linear tail with θ = 1
  have hτ : ∀ i, |1 * a i| * B ≤ 1 := fun i => by
    rw [one_mul]
    have : |a i| ≤ Real.sqrt M := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hMa i)
    calc |a i| * B ≤ Real.sqrt M * B := mul_le_mul_of_nonneg_right this hB
      _ ≤ 1 := by linarith
  have hτ' : ∀ i, |-1 * a i| * B ≤ 1 := fun i => by
    rw [neg_mul, abs_neg]; exact hτ i
  have l1 := lin_tail ν weights a (θ := 1) (r := Real.sqrt n / 2) zero_le_one
  have z1 := tiltNorm_prod_le weights hB 1 a hτ
  have z2 := tiltNorm_prod_le weights hB (-1) a hτ'
  rw [hS] at z1 z2
  simp only [one_pow, abs_one, abs_neg, one_mul, mul_one, neg_one_sq] at z1 z2 l1
  have zb : Real.exp (1 / 2 * 1 + B ^ 3 * ∑ i, |a i| ^ 3) ≤ Real.exp (1 / 2 + B ^ 3 * Real.sqrt M) := by
    gcongr; linarith
  have lb : (sample ν n).real {w | Real.sqrt n / 2 < |linW a w|} ≤
      2 * Real.exp (1 / 2 + B ^ 3 * Real.sqrt M - Real.sqrt n / 2) := by
    refine l1.trans ?_
    have hsum : (∏ i, tiltNorm ν (a i)) + ∏ i, tiltNorm ν (-1 * a i) ≤
        2 * Real.exp (1 / 2 + B ^ 3 * Real.sqrt M) := by
      have e1 : (fun i => 1 * a i) = fun i => a i := by funext i; ring
      have z1' : ∏ i, tiltNorm ν (a i) ≤ Real.exp (1 / 2 * 1 + B ^ 3 * ∑ i, |a i| ^ 3) := by
        simpa using z1
      have z2' : ∏ i, tiltNorm ν (-1 * a i) ≤ Real.exp (1 / 2 * 1 + B ^ 3 * ∑ i, |a i| ^ 3) := by
        simpa using z2
      linarith [z1', z2', zb]
    calc Real.exp (-(Real.sqrt n / 2)) * ((∏ i, tiltNorm ν (a i)) + ∏ i, tiltNorm ν (-1 * a i)) ≤
        Real.exp (-(Real.sqrt n / 2)) * (2 * Real.exp (1 / 2 + B ^ 3 * Real.sqrt M)) := by gcongr
      _ = 2 * Real.exp (1 / 2 + B ^ 3 * Real.sqrt M - Real.sqrt n / 2) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  simp only [A₂] at qb
  linarith

/-- **Strip at the maximum level for a resampled array**, on good weights. -/
theorem stripMax_resample {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (x : Rows n p) (w : Vec n) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev x i j ^ 2) (dmax : Fin p → ℝ) (hdmax : ∀ j i, dev x i j ^ 2 ≤ dmax j)
    {c u₁ T₀ Ξ η M : ℝ} {I : ℕ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M)
    (hMd : ∀ j, 4 * B ^ 2 * dmax j / ((∑ i, dev x i j ^ 2) / 4) ≤ M)
    (hw : ∀ i, |w i| ≤ B) (hQ : ∀ j, |quadQ (colA x j) w| ≤ 1 / 2)
    (hL : ∀ j, |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hT₀ : s * Real.sqrt M ≤ T₀) (hΞ : Ξ ^ 2 * M ≤ u₁ ^ 2)
    (Is : Fin p → Finset (Fin n)) (hI : ∀ j ∈ S, ∀ i ∈ Is j, u₁ ≤ Ξ * |colA (resample x w) j i|)
    (hIc : ∀ j ∈ S, I ≤ (Is j).card)
    (hτB : s * Real.sqrt M * B ≤ 1)
    (hshift : 4 * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * Real.sqrt M ≤ η)
    (hμ : (s * s + η / (4 * ((B ^ 2 + 1) ^ 2 * (1 / n)))) * M * (B ^ 2 + 1) ≤ 1) :
    stripMax ν (resample x w) s S ≤ S.card *
      (Real.exp (-(s ^ 2 / 2)) *
        (Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * Real.sqrt M) *
            (Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) +
              Real.exp (-(c * u₁ ^ 2)) ^ I)) +
          2 * Real.exp (-(η ^ 2 / (16 * ((B ^ 2 + 1) ^ 2 * M))) +
            2 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * M) +
            s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1) + B ^ 3) * Real.sqrt M)) +
      2 * Real.exp (-(1 / (4 * ((B ^ 2 + 1) ^ 2 * M))))) := by
  have hgood : ∀ j, (∑ i, dev x i j ^ 2) / 4 ≤ ∑ i, dev (resample x w) i j ^ 2 :=
    fun j => resample_norm_good x j hn (hD j) w (hQ j) (hL j)
  have hDr : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2 := fun j =>
    (div_pos (hD j) (by norm_num)).trans_le (hgood j)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact stripMax_rate ν weights hB (resample x w) s S hn hDr (m₄ := 1 / n) hc hu₁ hs hη hη1 hM
    (by positivity)
    (fun j _ i => (colA_resample_sq_le x w j hn hw (hdmax j) (div_pos (hD j) (by norm_num))
      (hgood j) i).trans (hMd j))
    (fun j _ => colA_quart_ge (resample x w) j (hDr j) hn)
    hdampT hT₀ hΞ Is hI hIc hτB hshift hμ

end Section811
end OrdinaryWildThreeHalves
