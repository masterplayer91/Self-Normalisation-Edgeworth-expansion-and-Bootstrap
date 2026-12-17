/-
  Multiplier means of the squared lift-perturbation entries `qEntry` on the bootstrap array.
  On good multipliers (bounded weights, `|Q_j| ≤ 1/2`, `L_j² ≤ n/4`) the entry is majorized by a
  quadratic polynomial in centred weighted column sums, whose multiplier mean is explicit:
  fourth-order column sums of the data, the data correlation error, and `1/n`.
-/
import SelfNormalized.Section814BlockXD

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Core of the correlation perturbation, in the normalizers `Vj, Vl`. -/
theorem corr_core (ρ P M Vj Vl : ℝ) (hρ : |ρ| ≤ 1) (hVj : 1 / 4 ≤ Vj) (hVj2 : Vj ≤ 2)
    (hVl : 1 / 4 ≤ Vl) :
    ((ρ + P - M) / Real.sqrt (Vj * Vl) - ρ) ^ 2 ≤
      64 * P ^ 2 + 64 * M ^ 2 + 64 * (1 - Vj) ^ 2 + 256 * (1 - Vl) ^ 2 := by
  have hu : 1 / 16 ≤ Vj * Vl := by
    have := mul_le_mul hVj hVl (by norm_num) (le_trans (by norm_num) hVj); linarith
  have hr2 : Real.sqrt (Vj * Vl) ^ 2 = Vj * Vl := Real.sq_sqrt (by linarith)
  have hr : 1 / 4 ≤ Real.sqrt (Vj * Vl) := by
    have : Real.sqrt (1 / 16) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hu
  generalize Real.sqrt (Vj * Vl) = r at hr2 hr ⊢
  have hr0 : 0 < r := by linarith
  have e : (ρ + P - M) / r - ρ = (P - M) / r + ρ * (1 - r) / r := by
    have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
    simp only [div_eq_mul_inv]; linear_combination ρ * hr'
  have h1r : |1 - r| ≤ |1 - Vj * Vl| := by
    have : 1 - Vj * Vl = (1 - r) * (1 + r) := by rw [← hr2]; ring
    rw [this, abs_mul]
    have : 1 ≤ |1 + r| := by rw [abs_of_pos (by linarith)]; linarith
    nlinarith [abs_nonneg (1 - r)]
  have hu1 : |1 - Vj * Vl| ≤ |1 - Vj| + 2 * |1 - Vl| := by
    have : 1 - Vj * Vl = (1 - Vj) + Vj * (1 - Vl) := by ring
    rw [this]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Vj)]
    have := mul_le_mul_of_nonneg_right hVj2 (abs_nonneg (1 - Vl))
    linarith
  have hinv : 1 / r ^ 2 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have p1 : ((P - M) / r) ^ 2 ≤ 16 * (2 * P ^ 2 + 2 * M ^ 2) := by
    rw [div_pow, div_eq_mul_one_div]
    have : (P - M) ^ 2 ≤ 2 * P ^ 2 + 2 * M ^ 2 := by nlinarith [sq_nonneg (P + M)]
    calc (P - M) ^ 2 * (1 / r ^ 2) ≤ (2 * P ^ 2 + 2 * M ^ 2) * 16 :=
          mul_le_mul this hinv (by positivity) (by positivity)
      _ = _ := by ring
  have hu2 : (1 - Vj * Vl) ^ 2 ≤ 2 * (1 - Vj) ^ 2 + 8 * (1 - Vl) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hu1 2
    rw [sq_abs] at h
    have h2 : (|1 - Vj| + 2 * |1 - Vl|) ^ 2 ≤ 2 * |1 - Vj| ^ 2 + 8 * |1 - Vl| ^ 2 := by
      nlinarith [sq_nonneg (|1 - Vj| - 2 * |1 - Vl|)]
    rw [sq_abs, sq_abs] at h2
    linarith
  have p2 : (ρ * (1 - r) / r) ^ 2 ≤ 16 * (1 - Vj * Vl) ^ 2 := by
    rw [div_pow, div_eq_mul_one_div, mul_pow]
    have hρ2 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    have h12 : (1 - r) ^ 2 ≤ (1 - Vj * Vl) ^ 2 := by
      rw [← sq_abs, ← sq_abs (1 - Vj * Vl)]; exact pow_le_pow_left₀ (abs_nonneg _) h1r 2
    calc ρ ^ 2 * (1 - r) ^ 2 * (1 / r ^ 2) ≤ 1 * (1 - Vj * Vl) ^ 2 * 16 :=
          mul_le_mul (mul_le_mul hρ2 h12 (sq_nonneg _) (by norm_num)) hinv (by positivity)
            (by positivity)
      _ = _ := by ring
  rw [e]
  have hsum : ((P - M) / r + ρ * (1 - r) / r) ^ 2 ≤
      2 * ((P - M) / r) ^ 2 + 2 * (ρ * (1 - r) / r) ^ 2 := by
    nlinarith [sq_nonneg ((P - M) / r - ρ * (1 - r) / r)]
  linarith

/-- **Correlation perturbation, scalar form.** -/
theorem corr_pert (ρ P Lj Ll Qj Ql N : ℝ) (hN : 0 < N) (hρ : |ρ| ≤ 1)
    (hQj : |Qj| ≤ 1 / 2) (hQl : |Ql| ≤ 1 / 2) (hLj : Lj ^ 2 ≤ N / 4) (hLl : Ll ^ 2 ≤ N / 4) :
    ((ρ + P - Lj * Ll / N) / Real.sqrt ((1 + Qj - Lj ^ 2 / N) * (1 + Ql - Ll ^ 2 / N)) - ρ) ^ 2 ≤
      600 * (P ^ 2 + Qj ^ 2 + Ql ^ 2 + (Lj ^ 2 + Ll ^ 2) / N) := by
  have rj : Lj ^ 2 / N ≤ 1 / 4 := by rw [div_le_iff₀ hN]; linarith
  have rl : Ll ^ 2 / N ≤ 1 / 4 := by rw [div_le_iff₀ hN]; linarith
  have rj0 : 0 ≤ Lj ^ 2 / N := by positivity
  have rl0 : 0 ≤ Ll ^ 2 / N := by positivity
  have aQj := abs_le.1 hQj
  have aQl := abs_le.1 hQl
  have hc := corr_core ρ P (Lj * Ll / N) (1 + Qj - Lj ^ 2 / N) (1 + Ql - Ll ^ 2 / N) hρ
    (by linarith) (by linarith) (by linarith)
  have hM : (Lj * Ll / N) ^ 2 = (Lj ^ 2 / N) * (Ll ^ 2 / N) := by ring
  have hM' : (Lj ^ 2 / N) * (Ll ^ 2 / N) ≤ Lj ^ 2 / N / 4 :=
    by have := mul_le_mul_of_nonneg_left rl rj0; linarith
  have ej : (1 - (1 + Qj - Lj ^ 2 / N)) ^ 2 = (Qj - Lj ^ 2 / N) ^ 2 := by ring
  have el : (1 - (1 + Ql - Ll ^ 2 / N)) ^ 2 = (Ql - Ll ^ 2 / N) ^ 2 := by ring
  have qj : (Qj - Lj ^ 2 / N) ^ 2 ≤ 2 * Qj ^ 2 + Lj ^ 2 / N / 2 := by
    have : (Lj ^ 2 / N) ^ 2 ≤ Lj ^ 2 / N / 4 := by
      have := mul_le_mul_of_nonneg_left rj rj0; rw [sq]; linarith
    have e : (Qj - Lj ^ 2 / N) ^ 2 = 2 * Qj ^ 2 + 2 * (Lj ^ 2 / N) ^ 2 - (Qj + Lj ^ 2 / N) ^ 2 := by
      ring
    rw [e]; linarith [sq_nonneg (Qj + Lj ^ 2 / N)]
  have ql : (Ql - Ll ^ 2 / N) ^ 2 ≤ 2 * Ql ^ 2 + Ll ^ 2 / N / 2 := by
    have : (Ll ^ 2 / N) ^ 2 ≤ Ll ^ 2 / N / 4 := by
      have := mul_le_mul_of_nonneg_left rl rl0; rw [sq]; linarith
    have e : (Ql - Ll ^ 2 / N) ^ 2 = 2 * Ql ^ 2 + 2 * (Ll ^ 2 / N) ^ 2 - (Ql + Ll ^ 2 / N) ^ 2 := by
      ring
    rw [e]; linarith [sq_nonneg (Ql + Ll ^ 2 / N)]
  rw [hM, ej, el] at hc
  have eN : (Lj ^ 2 + Ll ^ 2) / N = Lj ^ 2 / N + Ll ^ 2 / N := add_div _ _ _
  rw [eN]
  linarith [sq_nonneg P, sq_nonneg Qj, sq_nonneg Ql]

/-- Cross second-order sum of two unit data columns against the multipliers. -/
def crossP (x : Rows n p) (j l : Fin p) (w : Vec n) : ℝ :=
  ∑ i, colA x j i * colA x l i * (w i ^ 2 - 1)

/-- Fourth-order column sum `Σᵢ a_{ij}⁴` of the unit data column. -/
def c4 (x : Rows n p) (j : Fin p) : ℝ := ∑ i, colA x j i ^ 4

theorem lin_sq_le_of_abs (hn : 0 < n) {L : ℝ} (hL : |L| ≤ Real.sqrt n / 2) : L ^ 2 ≤ n / 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := pow_le_pow_left₀ (abs_nonneg _) hL 2
  rw [sq_abs, div_pow, Real.sq_sqrt hn'.le] at this; linarith

/-- **Bootstrap correlation against the data correlation** on good multipliers. -/
theorem corrS_resample_dev (hn : 0 < n) (x : Rows n p) (w : Vec n) (j l : Fin p)
    (hDj : 0 < ∑ i, dev x i j ^ 2) (hDl : 0 < ∑ i, dev x i l ^ 2)
    (hQj : |quadQ (colA x j) w| ≤ 1 / 2) (hQl : |quadQ (colA x l) w| ≤ 1 / 2)
    (hLj : |linW (colA x j) w| ≤ Real.sqrt n / 2) (hLl : |linW (colA x l) w| ≤ Real.sqrt n / 2) :
    (corrS (resample x w) j l - corrS x j l) ^ 2 ≤
      600 * (crossP x j l w ^ 2 + quadQ (colA x j) w ^ 2 + quadQ (colA x l) w ^ 2 +
        (linW (colA x j) w ^ 2 + linW (colA x l) w ^ 2) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have i1 : ∑ i, (w i * colA x j i) * (w i * colA x l i) = corrS x j l + crossP x j l w := by
    unfold corrS crossP; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have i2 : ∀ m, 0 < ∑ i, dev x i m ^ 2 →
      ∑ i, (w i * colA x m i) ^ 2 = 1 + quadQ (colA x m) w := fun m hD => by
    have h1 := colA_sq_sum x m hD
    unfold quadQ
    calc ∑ i, (w i * colA x m i) ^ 2 = ∑ i, colA x m i ^ 2 + ∑ i, colA x m i ^ 2 * (w i ^ 2 - 1) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h1]
  have i3 : ∀ m, ∑ k, w k * colA x m k = linW (colA x m) w := fun m => by
    unfold linW; exact Finset.sum_congr rfl fun i _ => by ring
  have Lj2 := lin_sq_le_of_abs hn hLj
  have Ll2 := lin_sq_le_of_abs hn hLl
  have pos : ∀ m, 0 < ∑ i, dev x i m ^ 2 → |quadQ (colA x m) w| ≤ 1 / 2 →
      linW (colA x m) w ^ 2 ≤ n / 4 →
      0 < ∑ i, (w i * colA x m i) ^ 2 - (∑ k, w k * colA x m k) ^ 2 / n := fun m hD hQ hL => by
    rw [i2 m hD, i3 m]
    have : linW (colA x m) w ^ 2 / n ≤ 1 / 4 := by rw [div_le_iff₀ hn']; linarith
    linarith [(abs_le.1 hQ).1]
  rw [corrS_resample hn x w j l hDj hDl (pos j hDj hQj Lj2) (pos l hDl hQl Ll2), i1,
    i2 j hDj, i2 l hDl, i3 j, i3 l]
  exact corr_pert _ _ _ _ _ _ _ hn' (corrS_abs_le_one' x j l) hQj hQl Lj2 Ll2

/-- `cubX² ≤ 4 quaY` for any array. -/
theorem cubX_sq_le (y : Rows n p) (j l : Fin p) : cubX y j l ^ 2 ≤ 4 * quaY y j l := by
  unfold cubX quaY
  set a := colA y j
  set b := colA y l
  have h1 : (∑ i, a i * b i ^ 2) ^ 2 ≤ (∑ i, a i ^ 2 * b i ^ 2) * ∑ i, b i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => a i * b i) b
    simp only [mul_pow] at this
    calc _ = (∑ i, a i * b i * b i) ^ 2 := by congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := this
  have h2 : (∑ i, a i ^ 2 * b i) ^ 2 ≤ (∑ i, a i ^ 2 * b i ^ 2) * ∑ i, a i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => a i * b i) a
    simp only [mul_pow] at this
    calc _ = (∑ i, a i * b i * a i) ^ 2 := by congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (∑ i, a i ^ 2 * b i ^ 2) * ∑ i, a i ^ 2 := this
  have hq : 0 ≤ ∑ i, a i ^ 2 * b i ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have ha := colA_sum_sq_le_one y j
  have hb := colA_sum_sq_le_one y l
  have h1' := h1.trans (mul_le_of_le_one_right hq hb)
  have h2' := h2.trans (mul_le_of_le_one_right hq ha)
  rw [Finset.sum_add_distrib]
  nlinarith [sq_nonneg ((∑ i, a i * b i ^ 2) - ∑ i, a i ^ 2 * b i)]

theorem quaY_nonneg (y : Rows n p) (j l : Fin p) : 0 ≤ quaY y j l :=
  Finset.sum_nonneg fun i _ => by positivity

theorem quaY_le_c4 (y : Rows n p) (j l : Fin p) : quaY y j l ≤ (c4 y j + c4 y l) / 2 := by
  unfold quaY c4
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (colA y j i ^ 2 - colA y l i ^ 2)]

/-- The good-multiplier majorant of the squared lift-perturbation entry. -/
def qMaj (ν : ProbabilityMeasure ℝ) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ B : ℝ)
    (j l : Fin p) (w : Vec n) : ℝ :=
  3 * (1200 * (crossP x j l w ^ 2 + quadQ (colA x j) w ^ 2 + quadQ (colA x l) w ^ 2 +
      (linW (colA x j) w ^ 2 + linW (colA x l) w ^ 2) / n) +
    2 * (corrS x j l - ∑ a, A j a * A l a) ^ 2 +
    (s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) +
      s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2 / 16 *
        (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2))

/-- **Pointwise bound on good multipliers.** -/
theorem qEntry_le_maj (ν : ProbabilityMeasure ℝ) (hn : 0 < n) (x : Rows n p) (w : Vec n)
    (A : Matrix (Fin p) (Fin p) ℝ) (s₁ : ℝ) {B : ℝ} (hw : ∀ i, |w i| ≤ B) (j l : Fin p)
    (hDj : 0 < ∑ i, dev x i j ^ 2) (hDl : 0 < ∑ i, dev x i l ^ 2)
    (hQj : |quadQ (colA x j) w| ≤ 1 / 2) (hQl : |quadQ (colA x l) w| ≤ 1 / 2)
    (hLj : |linW (colA x j) w| ≤ Real.sqrt n / 2) (hLl : |linW (colA x l) w| ≤ Real.sqrt n / 2) :
    qEntry ν (resample x w) A s₁ j l ≤ qMaj ν x A s₁ B j l w := by
  unfold qEntry qMaj
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y := resample x w
  set κ3 := s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2
  set κ4 := s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2
  have hc := corrS_resample_dev hn x w j l hDj hDl hQj hQl hLj hLl
  set ρ := corrS x j l
  set R := ∑ a, A j a * A l a
  have hcorr : (corrS y j l - R) ^ 2 ≤ 2 * (corrS y j l - ρ) ^ 2 + 2 * (ρ - R) ^ 2 := by
    nlinarith [sq_nonneg (corrS y j l - ρ - (ρ - R))]
  -- quartic sums of the bootstrap columns
  have q4 : ∀ m, 0 < ∑ i, dev x i m ^ 2 → |quadQ (colA x m) w| ≤ 1 / 2 →
      |linW (colA x m) w| ≤ Real.sqrt n / 2 → c4 y m ≤ 128 * B ^ 4 * c4 x m + 8 / n :=
    fun m hD hQ hL => by
    have h := colA_resample_quart_le x w m hn hw hD (resample_norm_good x m hn hD w hQ hL) hL
    have e : c4 x m = (∑ i, dev x i m ^ 4) / (∑ i, dev x i m ^ 2) ^ 2 := by
      unfold c4 colA
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt hD.le]
    unfold c4 at e ⊢
    rw [e, ← mul_div_assoc]; exact h
  have hY : quaY y j l ≤ 64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n := by
    have := quaY_le_c4 y j l
    have a1 := q4 j hDj hQj hLj
    have a2 := q4 l hDl hQl hLl
    linarith
  have hY1 : quaY y j l ≤ 1 := (le_abs_self _).trans (quaY_abs_le y j l)
  have hY0 := quaY_nonneg y j l
  have hYsq : quaY y j l ^ 2 ≤ quaY y j l := by nlinarith
  have hX := cubX_sq_le y j l
  have k3 : 0 ≤ κ3 := by positivity
  have k4 : 0 ≤ κ4 := by positivity
  have t3 : κ3 * cubX y j l ^ 2 / 4 ≤ κ3 * quaY y j l := by
    have := mul_le_mul_of_nonneg_left hX k3; linarith
  have hY2 : quaY y j l ^ 2 ≤ (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2 :=
    pow_le_pow_left₀ hY0 hY 2
  have t4 : κ4 * quaY y j l ^ 2 / 16 ≤ κ4 / 16 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hY2 k4; linarith
  have t34 : κ3 * quaY y j l ≤ κ3 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) :=
    mul_le_mul_of_nonneg_left hY k3
  linarith

theorem wsum_sq_integrable {ν : ProbabilityMeasure ℝ} (g : ℝ → ℝ) (gm : Measurable g) {G : ℝ}
    (hg : ∀ᵐ y ∂(ν : Measure ℝ), |g y| ≤ G) (a : Fin n → ℝ) :
    Integrable (fun w : Vec n => (∑ i, a i * g (w i)) ^ 2) (sample ν n) := by
  refine coord_bdd_integrable (C := (∑ i, |a i| * G) ^ 2) (by fun_prop) ?_
  have hall : ∀ᵐ w ∂sample ν n, ∀ i, |g (w i)| ≤ G := by
    rw [ae_all_iff]; intro i; exact coord_ae hg i
  filter_upwards [hall] with w hw
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)

theorem c4_nonneg (x : Rows n p) (j : Fin p) : 0 ≤ c4 x j :=
  Finset.sum_nonneg fun i _ => by positivity

/-- The multiplier mean of the majorant. -/
def qMean (ν : ProbabilityMeasure ℝ) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ B : ℝ)
    (j l : Fin p) : ℝ :=
  3 * (1200 * (((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * ((c4 x j + c4 x l) / 2 + c4 x j + c4 x l) +
      2 / n) +
    2 * (corrS x j l - ∑ a, A j a * A l a) ^ 2 +
    (s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) +
      s₁ ^ 4 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) ^ 2 / 16 *
        (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2))

theorem qMaj_nonneg (ν : ProbabilityMeasure ℝ) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ)
    (s₁ B : ℝ) (j l : Fin p) (w : Vec n) : 0 ≤ qMaj ν x A s₁ B j l w := by
  unfold qMaj
  have := c4_nonneg x j
  have := c4_nonneg x l
  positivity

/-- **Integrability and mean of the majorant.** -/
theorem qMaj_integral {ν : ProbabilityMeasure ℝ} {B₀ : ℝ} (weights : weightClass ν B₀)
    (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ B : ℝ) (j l : Fin p)
    (hDj : 0 < ∑ i, dev x i j ^ 2) (hDl : 0 < ∑ i, dev x i l ^ 2) :
    Integrable (qMaj ν x A s₁ B j l) (sample ν n) ∧
      ∫ w, qMaj ν x A s₁ B j l w ∂(sample ν n) ≤ qMean ν x A s₁ B j l := by
  set m4 := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  have hg2 : ∀ᵐ y ∂(ν : Measure ℝ), |y ^ 2 - 1| ≤ B₀ ^ 2 + 1 :=
    (weight_support weights).mono fun y hy => by
      have : y ^ 2 ≤ B₀ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg y) hy 2; rwa [sq_abs] at this
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hg1 : ∀ᵐ y ∂(ν : Measure ℝ), |id y| ≤ B₀ := weight_support weights
  have hmean2 : ∫ y, (y ^ 2 - 1) ∂(ν : Measure ℝ) = 0 := by
    rw [integral_sub (weight_pow_integrable weights 2) (integrable_const 1), weights.2.1]; simp
  have hmean1 : ∫ y, id y ∂(ν : Measure ℝ) = 0 := weights.1
  have hsq1 : ∫ y, id y ^ 2 ∂(ν : Measure ℝ) = 1 := weights.2.1
  have hsq2 := lift_sq_moment weights
  -- the five random terms in weighted-sum form
  set X1 := fun w : Vec n => (∑ i, (colA x j i * colA x l i) * (fun y => y ^ 2 - 1) (w i)) ^ 2
  set X2 := fun w : Vec n => (∑ i, colA x j i ^ 2 * (fun y => y ^ 2 - 1) (w i)) ^ 2
  set X3 := fun w : Vec n => (∑ i, colA x l i ^ 2 * (fun y => y ^ 2 - 1) (w i)) ^ 2
  set X4 := fun w : Vec n => (∑ i, colA x j i * id (w i)) ^ 2
  set X5 := fun w : Vec n => (∑ i, colA x l i * id (w i)) ^ 2
  have m2 : Measurable (fun y : ℝ => y ^ 2 - 1) := by fun_prop
  have I1 := wsum_sq_integrable (ν := ν) _ m2 hg2 (fun i => colA x j i * colA x l i)
  have I2 := wsum_sq_integrable (ν := ν) _ m2 hg2 (fun i => colA x j i ^ 2)
  have I3 := wsum_sq_integrable (ν := ν) _ m2 hg2 (fun i => colA x l i ^ 2)
  have I4 := wsum_sq_integrable (ν := ν) _ measurable_id hg1 (fun i => colA x j i)
  have I5 := wsum_sq_integrable (ν := ν) _ measurable_id hg1 (fun i => colA x l i)
  have V1 : ∫ w, X1 w ∂(sample ν n) = quaY x j l * (m4 - 1) := by
    simp only [X1]; rw [weighted_sum_sq _ m2 hg2 hmean2, hsq2]
    unfold quaY; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have V2 : ∫ w, X2 w ∂(sample ν n) = c4 x j * (m4 - 1) := by
    simp only [X2]; rw [weighted_sum_sq _ m2 hg2 hmean2, hsq2]
    unfold c4; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have V3 : ∫ w, X3 w ∂(sample ν n) = c4 x l * (m4 - 1) := by
    simp only [X3]; rw [weighted_sum_sq _ m2 hg2 hmean2, hsq2]
    unfold c4; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have V4 : ∫ w, X4 w ∂(sample ν n) = 1 := by
    simp only [X4]; rw [weighted_sum_sq _ measurable_id hg1 hmean1, hsq1, colA_sq_sum x j hDj]
    ring
  have V5 : ∫ w, X5 w ∂(sample ν n) = 1 := by
    simp only [X5]; rw [weighted_sum_sq _ measurable_id hg1 hmean1, hsq1, colA_sq_sum x l hDl]
    ring
  set c0 := 3 * (2 * (corrS x j l - ∑ a, A j a * A l a) ^ 2 +
    (s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) +
      s₁ ^ 4 * (m4 - 1) ^ 2 / 16 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2))
  have e : qMaj ν x A s₁ B j l = fun w =>
      c0 + (3600 * (X1 w + X2 w + X3 w) + (3600 / n) * (X4 w + X5 w)) := by
    funext w
    simp only [qMaj, X1, X2, X3, X4, X5, c0, crossP, quadQ, linW, id]
    have a1 : ∑ i, colA x j i * colA x l i * (w i ^ 2 - 1) =
        ∑ i, colA x j i * colA x l i * (w i ^ 2 - 1) := rfl
    have a4 : ∀ m, ∑ i, colA x m i * w i = ∑ i, colA x m i * w i := fun _ => rfl
    ring
  have J : Integrable (fun w => 3600 * (X1 w + X2 w + X3 w) + (3600 / n) * (X4 w + X5 w))
      (sample ν n) :=
    (((I1.add I2).add I3).const_mul _).add ((I4.add I5).const_mul _)
  refine ⟨?_, ?_⟩
  · rw [e]; exact (integrable_const c0).add J
  · have h12 : Integrable (fun w => X1 w + X2 w) (sample ν n) := I1.add I2
    have h123 : Integrable (fun w => X1 w + X2 w + X3 w) (sample ν n) := h12.add I3
    have h45 : Integrable (fun w => X4 w + X5 w) (sample ν n) := I4.add I5
    have hA : Integrable (fun w => 3600 * (X1 w + X2 w + X3 w)) (sample ν n) := h123.const_mul _
    have hB : Integrable (fun w => 3600 / (n : ℝ) * (X4 w + X5 w)) (sample ν n) := h45.const_mul _
    rw [e, integral_add (integrable_const c0) J, integral_const, smul_eq_mul,
      integral_add hA hB, integral_const_mul, integral_const_mul, integral_add h12 I3,
      integral_add I1 I2, integral_add I4 I5, V1, V2, V3, V4, V5]
    have hm4 : 0 ≤ m4 - 1 := by rw [← hsq2]; exact integral_nonneg fun y => sq_nonneg _
    have hY := quaY_le_c4 x j l
    have hY' := mul_le_mul_of_nonneg_right hY hm4
    simp only [measureReal_univ_eq_one, one_mul]
    unfold qMean
    have hm : (∫ w, w ^ 4 ∂(ν : Measure ℝ)) = m4 := rfl
    rw [hm]
    have hc0 : c0 = 3 * (2 * (corrS x j l - ∑ a, A j a * A l a) ^ 2 +
      (s₁ ^ 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) +
        s₁ ^ 4 * (m4 - 1) ^ 2 / 16 * (64 * B ^ 4 * (c4 x j + c4 x l) + 8 / n) ^ 2)) := rfl
    rw [hc0]
    have e2 : (3600 : ℝ) / n * (1 + 1) = 3 * (1200 * (2 / n)) := by ring
    linarith

/-- **Multiplier mean of the squared lift-perturbation entry.** -/
theorem qEntry_mean {ν : ProbabilityMeasure ℝ} {B₀ : ℝ} (weights : weightClass ν B₀)
    (hn : 0 < n) (x : Rows n p) (A : Matrix (Fin p) (Fin p) ℝ) (s₁ B : ℝ) (j l : Fin p)
    (hDj : 0 < ∑ i, dev x i j ^ 2) (hDl : 0 < ∑ i, dev x i l ^ 2)
    (bad : Set (Vec n)) (hbad : MeasurableSet bad)
    (hw : ∀ w ∉ bad, ∀ i, |w i| ≤ B)
    (hQ : ∀ w ∉ bad, ∀ m, |quadQ (colA x m) w| ≤ 1 / 2)
    (hL : ∀ w ∉ bad, ∀ m, |linW (colA x m) w| ≤ Real.sqrt n / 2) :
    ∫ w, qEntry ν (resample x w) A s₁ j l ∂(sample ν n) ≤
      qMean ν x A s₁ B j l + qBound ν A s₁ j l * (sample ν n).real bad := by
  obtain ⟨Im, hm⟩ := qMaj_integral (B := B) (s₁ := s₁) (A := A) weights x j l hDj hDl
  have Ib : Integrable (bad.indicator fun _ : Vec n => qBound ν A s₁ j l) (sample ν n) :=
    (integrable_const _).indicator hbad
  have hpt : ∀ w, qEntry ν (resample x w) A s₁ j l ≤
      qMaj ν x A s₁ B j l w + bad.indicator (fun _ => qBound ν A s₁ j l) w := fun w => by
    by_cases hb : w ∈ bad
    · rw [Set.indicator_of_mem hb]
      have := qMaj_nonneg ν x A s₁ B j l w
      have := qEntry_le ν (resample x w) A s₁ j l
      linarith
    · rw [Set.indicator_of_not_mem hb, add_zero]
      exact qEntry_le_maj ν hn x w A s₁ (hw w hb) j l hDj hDl (hQ w hb j) (hQ w hb l)
        (hL w hb j) (hL w hb l)
  calc ∫ w, qEntry ν (resample x w) A s₁ j l ∂(sample ν n)
      ≤ ∫ w, (qMaj ν x A s₁ B j l w + bad.indicator (fun _ => qBound ν A s₁ j l) w)
          ∂(sample ν n) :=
        integral_mono (qEntry_integrable ν x A s₁ j l) (Im.add Ib) hpt
    _ = (∫ w, qMaj ν x A s₁ B j l w ∂(sample ν n)) + qBound ν A s₁ j l * (sample ν n).real bad := by
        rw [integral_add Im Ib, integral_indicator_const _ hbad, smul_eq_mul, mul_comm]
    _ ≤ _ := by linarith

end Section811
end OrdinaryWildThreeHalves
