/-
  (W4) route, the strip at the maximum: summing `colStrip_rate` over the retained columns, and the
  data-level fourth moment of the resampled columns on the good multiplier set.
-/
import SelfNormalized.Section814W4Rate

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

theorem sum_abs_cube_le (a : Vec n) (hS : ∑ i, a i ^ 2 = 1) :
    ∑ i, |a i| ^ 3 ≤ Real.sqrt (∑ i, a i ^ 4) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i|) (fun i => a i ^ 2)
  have e1 : ∑ i, |a i| * a i ^ 2 = ∑ i, |a i| ^ 3 :=
    sum_congr rfl fun i _ => by rw [← sq_abs (a i)]; ring
  have e2 : ∑ i, |a i| ^ 2 = 1 := by simp only [sq_abs]; exact hS
  have e3 : ∑ i, (a i ^ 2) ^ 2 = ∑ i, a i ^ 4 := sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3, one_mul] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem fourth_sub_le (u v : ℝ) : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  nlinarith [sq_nonneg (u + v), sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2),
    sq_nonneg (u ^ 2 + v ^ 2), sq_nonneg (u * v), sq_nonneg ((u - v) ^ 2 - (u + v) ^ 2)]

/-- **Fourth moment of a resampled column** on the good multiplier set:
`Σ colA⁴ ≤ 128 B⁴ Σdᵢ⁴/D² + 8/n`. -/
theorem colA_resample_quart_le {p : ℕ} (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    {B : ℝ} (hw : ∀ i, |w i| ≤ B) (hD : 0 < ∑ i, dev x i j ^ 2)
    (hden : (∑ i, dev x i j ^ 2) / 4 ≤ ∑ i, dev (resample x w) i j ^ 2)
    (hL : |linW (colA x j) w| ≤ Real.sqrt n / 2) :
    ∑ i, colA (resample x w) j i ^ 4 ≤
      128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n := by
  set D := ∑ i, dev x i j ^ 2
  set Dr := ∑ i, dev (resample x w) i j ^ 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDr : 0 < Dr := (div_pos hD (by norm_num)).trans_le hden
  set μ := (∑ k, resample x w k j) / n
  have hdev : ∀ i, dev (resample x w) i j = w i * dev x i j - μ := fun i => rfl
  have hsumwd : ∑ k, resample x w k j = Real.sqrt D * linW (colA x j) w := by
    unfold linW colA
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    show w k * dev x k j = _
    have : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    field_simp
    ring
  have hμ : |μ| ≤ Real.sqrt D * (Real.sqrt n / 2) / n := by
    simp only [μ]
    rw [abs_div, abs_of_pos hn', hsumwd, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
  have hμ4 : μ ^ 4 ≤ D ^ 2 / (16 * n ^ 2) := by
    have h1 : μ ^ 4 = |μ| ^ 4 := ((Even.pow_abs (⟨2, by norm_num⟩ : Even 4) μ)).symm
    have h0 : (0 : ℝ) ≤ Real.sqrt D * (Real.sqrt n / 2) / n := by positivity
    have h2 := pow_le_pow_left₀ (abs_nonneg μ) hμ 4
    have e : (Real.sqrt D * (Real.sqrt n / 2) / n) ^ 4 = D ^ 2 / (16 * n ^ 2) := by
      rw [div_pow, mul_pow, div_pow]
      rw [show Real.sqrt D ^ 4 = (Real.sqrt D ^ 2) ^ 2 by ring,
        show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring,
        Real.sq_sqrt hD.le, Real.sq_sqrt hn'.le]
      field_simp; ring
    rw [h1]; linarith [e ▸ h2]
  have hw4 : ∀ i, w i ^ 4 ≤ B ^ 4 := fun i => by
    rw [← Even.pow_abs (⟨2, by norm_num⟩ : Even 4) (w i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 4
  have h4 : ∑ i, dev (resample x w) i j ^ 4 ≤ 8 * B ^ 4 * (∑ i, dev x i j ^ 4) + D ^ 2 / (2 * n) := by
    calc ∑ i, dev (resample x w) i j ^ 4 ≤ ∑ i, 8 * ((w i * dev x i j) ^ 4 + μ ^ 4) :=
          sum_le_sum fun i _ => by rw [hdev]; exact fourth_sub_le _ _
      _ ≤ ∑ i, 8 * (B ^ 4 * dev x i j ^ 4 + D ^ 2 / (16 * n ^ 2)) := sum_le_sum fun i _ => by
          rw [mul_pow]
          have := mul_le_mul_of_nonneg_right (hw4 i) (by positivity : (0:ℝ) ≤ dev x i j ^ 4)
          linarith
      _ = 8 * B ^ 4 * (∑ i, dev x i j ^ 4) + D ^ 2 / (2 * n) := by
          simp only [mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_sum]
          field_simp; ring
  have hcol : ∑ i, colA (resample x w) j i ^ 4 = (∑ i, dev (resample x w) i j ^ 4) / Dr ^ 2 := by
    simp only [colA, div_pow, ← sum_div]
    congr 1
    rw [show Real.sqrt Dr ^ 4 = (Real.sqrt Dr ^ 2) ^ 2 by ring, Real.sq_sqrt hDr.le]
  rw [hcol, div_le_iff₀ (by positivity)]
  have hDr2 : D ^ 2 / 16 ≤ Dr ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ D / 4) hden 2
    linarith [show (D / 4) ^ 2 = D ^ 2 / 16 by ring]
  have hpos : 0 ≤ 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / D ^ 2 + 8 / n := by positivity
  calc ∑ i, dev (resample x w) i j ^ 4 ≤ 8 * B ^ 4 * (∑ i, dev x i j ^ 4) + D ^ 2 / (2 * n) := h4
    _ = (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / D ^ 2 + 8 / n) * (D ^ 2 / 16) := by
        field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDr2 hpos

/-- The (W4) price of one column at explicit sizes. -/
def w4Col (B s c M m₄ Ξ : ℝ) : ℝ :=
  4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) +
    4 * Real.exp (-(s ^ 2 / 2)) *
      Real.exp (s ^ 3 * B ^ 3 * Real.sqrt m₄ + 2 * s ^ 2 * (2 * s * B * (B ^ 2 + 1) * Real.sqrt m₄) +
        8 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * m₄) + 1) *
      (2 * s / Real.sqrt (c / 2) * (32 * ((B ^ 2 + 1) ^ 2 * m₄) +
          2 * (2 * s * B * (B ^ 2 + 1) * Real.sqrt m₄) ^ 2) +
        Real.exp (-(c * Ξ ^ 2 / 4)))

/-- **(W4) strip at the maximum.** Each retained column costs `w4Col`. -/
theorem stripMax_W4 {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j ∈ S, 0 < ∑ i, dev y i j ^ 2) {c u₁ T₀ : ℝ} (M m₄ Ξ : Fin p → ℝ)
    (hs : 0 < s) (hc : 0 < c) (hu₁ : 0 < u₁) (hΞ : ∀ j ∈ S, 0 ≤ Ξ j)
    (hm₄ : ∀ j ∈ S, 0 < m₄ j) (hM : ∀ j ∈ S, 0 < M j)
    (hMa : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M j) (hM4 : ∀ j ∈ S, M j ≤ 1 / 4)
    (h4 : ∀ j ∈ S, ∑ i, colA y j i ^ 4 ≤ m₄ j)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ j ∈ S, ∀ i, |s * colA y j i| ≤ T₀) (ha : ∀ j ∈ S, ∀ i, Ξ j ^ 2 * colA y j i ^ 2 ≤ u₁ ^ 2)
    (hτB : ∀ j ∈ S, ∀ i, |s * colA y j i| * B ≤ 1)
    (hsM : ∀ j ∈ S, 2 * s ^ 2 * M j * (B ^ 2 + 1) ≤ 1 / 2) :
    stripMax ν y s S ≤ ∑ j ∈ S, w4Col B s c (M j) (m₄ j) (Ξ j) := by
  unfold stripMax
  refine sum_le_sum fun j hj => ?_
  rw [stripSet_eq y s j hn (hD j hj)]
  have hS := colA_sq_sum y j (hD j hj)
  have h3 : ∑ i, |colA y j i| ^ 3 ≤ Real.sqrt (m₄ j) :=
    (sum_abs_cube_le _ hS).trans (Real.sqrt_le_sqrt (h4 j hj))
  exact colStrip_rate ν weights hB (colA y j) hs hc hu₁ (hΞ j hj) (hm₄ j hj) hS (hMa j hj)
    (hM4 j hj) (h4 j hj) (hM j hj) h3 hdampT (hθ j hj) (ha j hj) (hτB j hj) (hsM j hj)

/-- **(W4) strip at the maximum for resampled data**, on the good multiplier set, with data-level
sizes `M_j = 16B² dmax_j/D_j` and `m₄_j = 128B⁴Σd⁴/D_j² + 8/n`, and the Gaussian region
`Ξ_j = u₁/√M_j`. -/
theorem stripMax_W4_resample {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (x : Rows n p) (w : Vec n) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev x i j ^ 2) (dmax : Fin p → ℝ) (hdmax : ∀ j i, dev x i j ^ 2 ≤ dmax j)
    {c u₁ T₀ : ℝ} (hs : 0 < s) (hc : 0 < c) (hu₁ : 0 < u₁)
    (hw : ∀ i, |w i| ≤ B) (hQ : ∀ j, |quadQ (colA x j) w| ≤ 1 / 2)
    (hL : ∀ j, |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hMpos : ∀ j ∈ S, 0 < 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
    (hM4 : ∀ j ∈ S, 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2) ≤ 1 / 4)
    (hT₀ : ∀ j ∈ S, s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) ≤ T₀)
    (hτB : ∀ j ∈ S, s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * B ≤ 1)
    (hsM : ∀ j ∈ S, 2 * s ^ 2 * (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * (B ^ 2 + 1) ≤ 1 / 2) :
    stripMax ν (resample x w) s S ≤ ∑ j ∈ S, w4Col B s c
      (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
      (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)
      (u₁ / Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set M : Fin p → ℝ := fun j => 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)
  have hgood : ∀ j, (∑ i, dev x i j ^ 2) / 4 ≤ ∑ i, dev (resample x w) i j ^ 2 :=
    fun j => resample_norm_good x j hn (hD j) w (hQ j) (hL j)
  have hDr : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2 := fun j =>
    (div_pos (hD j) (by norm_num)).trans_le (hgood j)
  have hMa : ∀ j, ∀ i, colA (resample x w) j i ^ 2 ≤ M j := fun j i => by
    have := colA_resample_sq_le x w j hn hw (hdmax j) (div_pos (hD j) (by norm_num)) (hgood j) i
    refine this.trans (le_of_eq ?_)
    simp only [M]; field_simp; ring
  have habs : ∀ j, ∀ i, |colA (resample x w) j i| ≤ Real.sqrt (M j) := fun j i => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hMa j i)
  refine stripMax_W4 ν weights hB (resample x w) s S hn (fun j _ => hDr j) M
    (fun j => 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)
    (fun j => u₁ / Real.sqrt (M j)) hs hc hu₁ (fun j _ => by positivity)
    (fun j _ => by
      have : 0 ≤ 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 := by positivity
      have : 0 < 8 / (n : ℝ) := by positivity
      linarith)
    hMpos (fun j _ i => hMa j i) hM4
    (fun j _ => colA_resample_quart_le x w j hn hw (hD j) (hgood j) (hL j))
    hdampT
    (fun j hj i => by
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left (habs j i) hs.le).trans (hT₀ j hj))
    (fun j hj i => by
      have hMj := hMpos j hj
      have hsq : 0 < Real.sqrt (M j) := Real.sqrt_pos.mpr hMj
      rw [div_pow, Real.sq_sqrt hMj.le, div_mul_eq_mul_div, div_le_iff₀ hMj]
      exact mul_le_mul_of_nonneg_left (hMa j i) (sq_nonneg _))
    (fun j hj i => by
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (habs j i) hs.le) hB).trans
        (hτB j hj))
    hsM

end Section811
end OrdinaryWildThreeHalves
