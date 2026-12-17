/-
  GAP 6, part 9: linearization in the weights of the cubic/quartic lift terms `liftX`, `liftY`
  of the covariance width (pairs of regular columns).
-/
import SelfNormalized.Section814CovRQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

theorem liftR_eq_sq {k : ℕ} (y : Rows n p) (e : Fin k → Fin p) (t : ℝ) (l : Fin k) (i : Fin n) :
    liftR y e t l i = -t / 2 * liftA y e l i ^ 2 := by
  unfold liftR liftA
  rw [div_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  ring

theorem liftA_resample (x : Rows n p) (w : Vec n) (j : Fin p) (i : Fin n) (hn : 0 < n)
    (hD : 0 < ∑ k, dev x k j ^ 2) (hv : 0 < vRes x w j) :
    liftA (resample x w) id j i =
      (1 / Real.sqrt (vRes x w j)) * (w i * colA x j i - linW (colA x j) w / n) := by
  set D := ∑ k, dev x k j ^ 2
  have hN : ∑ k, dev (resample x w) k j ^ 2 = D * vRes x w j := by
    rw [sum_dev_resample x w j hn hD]; simp only [vRes, D]; ring
  have hdv := dev_resample_colA x w i j hD
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsv : 0 < Real.sqrt (vRes x w j) := Real.sqrt_pos.mpr hv
  unfold liftA
  simp only [id]
  rw [hN, hdv, Real.sqrt_mul hD.le]
  field_simp
  ring

/-- Coefficient perturbation: `x = r (z − m)`. -/
theorem x_pert {z m r ρ : ℝ} (hr2 : |r| ≤ 2) (hr1 : |r - 1| ≤ ρ) :
    |r * (z - m) - z| ≤ ρ * |z| + 2 * |m| ∧ |r * (z - m)| ≤ 2 * (|z| + |m|) := by
  constructor
  · have e : r * (z - m) - z = (r - 1) * z - r * m := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hr2 (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hr2 ((abs_sub _ _).trans le_rfl) (abs_nonneg _) (by norm_num)

/-- Telescoping for a product of four factors. -/
theorem prod4_sub_le (f g : Fin 4 → ℝ) {M δ : ℝ} (hf : ∀ q, |f q| ≤ M) (hg : ∀ q, |g q| ≤ M)
    (hd : ∀ q, |f q - g q| ≤ δ) : |∏ q, f q - ∏ q, g q| ≤ 4 * δ * M ^ 3 := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have e : f 0 * f 1 * f 2 * f 3 - g 0 * g 1 * g 2 * g 3 =
      (f 0 - g 0) * f 1 * f 2 * f 3 + g 0 * (f 1 - g 1) * f 2 * f 3 +
        g 0 * g 1 * (f 2 - g 2) * f 3 + g 0 * g 1 * g 2 * (f 3 - g 3) := by ring
  rw [e]
  have m4 : ∀ {a b c d A B C D : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |d| ≤ D →
      |a * b * c * d| ≤ A * B * C * D := fun ha hb hc hd => by
    rw [abs_mul]
    exact mul_le_mul (abs_mul3_le ha hb hc) hd (abs_nonneg _)
      (mul_nonneg (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))
        ((abs_nonneg _).trans hc))
  have h1 := m4 (hd 0) (hf 1) (hf 2) (hf 3)
  have h2 := m4 (hg 0) (hd 1) (hf 2) (hf 3)
  have h3 := m4 (hg 0) (hg 1) (hd 2) (hf 3)
  have h4 := m4 (hg 0) (hg 1) (hg 2) (hd 3)
  have a1 := abs_add ((f 0 - g 0) * f 1 * f 2 * f 3 + g 0 * (f 1 - g 1) * f 2 * f 3 +
        g 0 * g 1 * (f 2 - g 2) * f 3) (g 0 * g 1 * g 2 * (f 3 - g 3))
  have a2 := abs_add ((f 0 - g 0) * f 1 * f 2 * f 3 + g 0 * (f 1 - g 1) * f 2 * f 3)
        (g 0 * g 1 * (f 2 - g 2) * f 3)
  have a3 := abs_add ((f 0 - g 0) * f 1 * f 2 * f 3) (g 0 * (f 1 - g 1) * f 2 * f 3)
  have : δ * M * M * M + M * δ * M * M + M * M * δ * M + M * M * M * δ = 4 * δ * M ^ 3 := by ring
  linarith

/-- Reference rows of the cubic and quartic lift terms. -/
def XrefRow (x : Rows n p) (t : ℝ) (j l : Fin p) (i : Fin n) (y : ℝ) : ℝ :=
  -t / 2 * ((y * colA x j i) * (y * colA x l i) ^ 2 + (y * colA x j i) ^ 2 * (y * colA x l i))
def YrefRow (x : Rows n p) (t : ℝ) (j l : Fin p) (i : Fin n) (y : ℝ) : ℝ :=
  t ^ 2 / 4 * ((y * colA x j i) ^ 2 * (y * colA x l i) ^ 2)

/-- **Pair linearization of `liftX`, `liftY`.** -/
theorem liftXY_lin (x : Rows n p) (w : Vec n) (t : ℝ) (j l : Fin p) (hn : 0 < n)
    (hDj : 0 < ∑ k, dev x k j ^ 2) (hDl : 0 < ∑ k, dev x k l ^ 2)
    (hgj : |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2)
    (hgl : |quadQ (colA x l) w| + linW (colA x l) w ^ 2 / n ≤ 1 / 2)
    (ζ : Fin n → ℝ) {μ ρ : ℝ}
    (hz : ∀ i, |w i * colA x j i| ≤ ζ i ∧ |w i * colA x l i| ≤ ζ i)
    (hμ : |linW (colA x j) w / n| ≤ μ ∧ |linW (colA x l) w / n| ≤ μ)
    (hρ : ρcol x w j ≤ ρ ∧ ρcol x w l ≤ ρ) :
    |liftX (resample x w) t j l - ∑ i, XrefRow x t j l i (w i)| ≤
        3 * |t| * ∑ i, (ρ * ζ i + 2 * μ) * (2 * (ζ i + μ)) ^ 2 ∧
      |liftY (resample x w) t j l - ∑ i, YrefRow x t j l i (w i)| ≤
        t ^ 2 * ∑ i, (ρ * ζ i + 2 * μ) * (2 * (ζ i + μ)) ^ 3 := by
  -- entries
  have hv : ∀ c, 0 < ∑ k, dev x k c ^ 2 →
      |quadQ (colA x c) w| + linW (colA x c) w ^ 2 / n ≤ 1 / 2 → 0 < vRes x w c := fun c _ hg => by
    unfold vRes
    have : 0 ≤ linW (colA x c) w ^ 2 / n := by positivity
    linarith [neg_abs_le (quadQ (colA x c) w)]
  have ent : ∀ c, 0 < ∑ k, dev x k c ^ 2 →
      |quadQ (colA x c) w| + linW (colA x c) w ^ 2 / n ≤ 1 / 2 → ρcol x w c ≤ ρ →
      |linW (colA x c) w / n| ≤ μ → (∀ i, |w i * colA x c i| ≤ ζ i) → ∀ i,
      |liftA (resample x w) id c i - w i * colA x c i| ≤ ρ * ζ i + 2 * μ ∧
      |liftA (resample x w) id c i| ≤ 2 * (ζ i + μ) ∧ |w i * colA x c i| ≤ 2 * (ζ i + μ) :=
    fun c hD hg hρc hμc hzc i => by
      rw [liftA_resample x w c i hn hD (hv c hD hg)]
      have hL0 : 0 ≤ linW (colA x c) w ^ 2 / n := by positivity
      have hrb := ratio_bounds hg hL0
      have hvr : vRes x w c = 1 + quadQ (colA x c) w - linW (colA x c) w ^ 2 / n := rfl
      rw [← hvr] at hrb
      obtain ⟨d1, d2⟩ := x_pert (z := w i * colA x c i) (m := linW (colA x c) w / n) hrb.1 hrb.2
      have hz0 := abs_nonneg (w i * colA x c i)
      have hρ0 : 0 ≤ ρcol x w c := by unfold ρcol; positivity
      have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hμc
      refine ⟨d1.trans ?_, d2.trans ?_, ?_⟩
      · have : ρcol x w c * |w i * colA x c i| ≤ ρ * ζ i :=
          mul_le_mul hρc (hzc i) hz0 (hρ0.trans hρc)
        simp only [ρcol] at this
        linarith
      · linarith [hzc i]
      · linarith [hzc i]
  obtain ⟨hρj, hρl⟩ := hρ
  obtain ⟨hμj, hμl⟩ := hμ
  have Ej := ent j hDj hgj hρj hμj fun i => (hz i).1
  have El := ent l hDl hgl hρl hμl fun i => (hz i).2
  have hR : ∀ c i, liftR (resample x w) id t c i = -t / 2 * liftA (resample x w) id c i ^ 2 :=
    fun c i => liftR_eq_sq _ _ t c i
  constructor
  · unfold liftX
    simp only [hR]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    set zj := w i * colA x j i
    set zl := w i * colA x l i
    set M := 2 * (ζ i + μ)
    set δ := ρ * ζ i + 2 * μ
    have Aj := Ej i
    have Al := El i
    have p1 := prod3_sub_le ![liftA (resample x w) id j i, liftA (resample x w) id l i, liftA (resample x w) id l i] ![zj, zl, zl] (M := M) (δ := δ)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.2.1 | exact Al.2.1)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.2.2 | exact Al.2.2)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.1 | exact Al.1)
    have p2 := prod3_sub_le ![liftA (resample x w) id j i, liftA (resample x w) id j i, liftA (resample x w) id l i] ![zj, zj, zl] (M := M) (δ := δ)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.2.1 | exact Al.2.1)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.2.2 | exact Al.2.2)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.1 | exact Al.1)
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at p1 p2
    have e : liftA (resample x w) id j i * (-t / 2 * liftA (resample x w) id l i ^ 2) + -t / 2 * liftA (resample x w) id j i ^ 2 * liftA (resample x w) id l i - XrefRow x t j l i (w i) =
        -t / 2 * ((liftA (resample x w) id j i * liftA (resample x w) id l i * liftA (resample x w) id l i - zj * zl * zl) + (liftA (resample x w) id j i * liftA (resample x w) id j i * liftA (resample x w) id l i - zj * zj * zl)) := by
      unfold XrefRow; simp only [zj, zl]; ring
    rw [e, abs_mul, abs_div, abs_neg, abs_two]
    have ht := abs_nonneg t
    have := abs_add (liftA (resample x w) id j i * liftA (resample x w) id l i * liftA (resample x w) id l i - zj * zl * zl) (liftA (resample x w) id j i * liftA (resample x w) id j i * liftA (resample x w) id l i - zj * zj * zl)
    calc |t| / 2 * |liftA (resample x w) id j i * liftA (resample x w) id l i * liftA (resample x w) id l i - zj * zl * zl + (liftA (resample x w) id j i * liftA (resample x w) id j i * liftA (resample x w) id l i - zj * zj * zl)|
        ≤ |t| / 2 * (3 * δ * M ^ 2 + 3 * δ * M ^ 2) :=
          mul_le_mul_of_nonneg_left (this.trans (add_le_add p1 p2)) (by positivity)
      _ = 3 * |t| * (δ * M ^ 2) := by ring
  · unfold liftY
    simp only [hR]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    set zj := w i * colA x j i
    set zl := w i * colA x l i
    set M := 2 * (ζ i + μ)
    set δ := ρ * ζ i + 2 * μ
    have Aj := Ej i
    have Al := El i
    have p1 := prod4_sub_le ![liftA (resample x w) id j i, liftA (resample x w) id j i, liftA (resample x w) id l i, liftA (resample x w) id l i] ![zj, zj, zl, zl] (M := M) (δ := δ)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.2.1 | exact Al.2.1)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.2.2 | exact Al.2.2)
      (fun q => by fin_cases q <;> simp <;> first | exact Aj.1 | exact Al.1)
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at p1
    have e : -t / 2 * liftA (resample x w) id j i ^ 2 * (-t / 2 * liftA (resample x w) id l i ^ 2) - YrefRow x t j l i (w i) =
        t ^ 2 / 4 * (liftA (resample x w) id j i * liftA (resample x w) id j i * liftA (resample x w) id l i * liftA (resample x w) id l i - zj * zj * zl * zl) := by
      unfold YrefRow; simp only [zj, zl]; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 4)]
    calc t ^ 2 / 4 * |liftA (resample x w) id j i * liftA (resample x w) id j i * liftA (resample x w) id l i * liftA (resample x w) id l i - zj * zj * zl * zl|
        ≤ t ^ 2 / 4 * (4 * δ * M ^ 3) := mul_le_mul_of_nonneg_left p1 (by positivity)
      _ = t ^ 2 * (δ * M ^ 3) := by ring

theorem liftA_sq_sum_le (y : Rows n p) (j : Fin p) : ∑ i, liftA y id j i ^ 2 ≤ 1 := by
  unfold liftA
  simp only [id, div_pow]
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_div]
  rcases (sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (dev y i j)).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [div_self h.ne']

theorem liftA_abs_le_one (y : Rows n p) (j : Fin p) (i : Fin n) : |liftA y id j i| ≤ 1 := by
  have h := liftA_sq_sum_le y j
  have hi : liftA y id j i ^ 2 ≤ 1 :=
    (single_le_sum (f := fun i => liftA y id j i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (liftA y id j i ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hi
    _ = 1 := Real.sqrt_one

/-- Crude size of the cubic and quartic lift terms. -/
theorem liftXY_crude (y : Rows n p) (t : ℝ) (j l : Fin p) :
    |liftX y t j l| ≤ |t| ∧ |liftY y t j l| ≤ t ^ 2 / 4 := by
  have hR : ∀ c i, liftR y id t c i = -t / 2 * liftA y id c i ^ 2 := fun c i =>
    liftR_eq_sq _ _ t c i
  have sj := liftA_sq_sum_le y j
  have sl := liftA_sq_sum_le y l
  have bj := liftA_abs_le_one y j
  have bl := liftA_abs_le_one y l
  constructor
  · unfold liftX
    simp only [hR]
    have e : ∀ i, liftA y id j i * (-t / 2 * liftA y id l i ^ 2) +
        -t / 2 * liftA y id j i ^ 2 * liftA y id l i =
        -t / 2 * (liftA y id j i * liftA y id l i ^ 2 + liftA y id j i ^ 2 * liftA y id l i) :=
      fun i => by ring
    simp only [e]
    rw [← mul_sum, abs_mul, abs_div, abs_neg, abs_two]
    have h1 : |∑ i, (liftA y id j i * liftA y id l i ^ 2 + liftA y id j i ^ 2 * liftA y id l i)| ≤ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |liftA y id j i * liftA y id l i ^ 2 + liftA y id j i ^ 2 * liftA y id l i|
          ≤ ∑ i, (liftA y id l i ^ 2 + liftA y id j i ^ 2) := sum_le_sum fun i _ => by
            refine (abs_add _ _).trans ?_
            rw [abs_mul, abs_mul, abs_pow, abs_pow]
            have a1 := mul_le_mul_of_nonneg_right (bj i) (sq_nonneg |liftA y id l i|)
            have a2 := mul_le_mul_of_nonneg_left (bl i) (sq_nonneg |liftA y id j i|)
            rw [sq_abs] at a1 a2; rw [sq_abs, sq_abs]
            linarith
        _ ≤ 2 := by rw [sum_add_distrib]; linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |t| / 2)
    linarith
  · unfold liftY
    simp only [hR]
    have e : ∀ i, -t / 2 * liftA y id j i ^ 2 * (-t / 2 * liftA y id l i ^ 2) =
        t ^ 2 / 4 * (liftA y id j i ^ 2 * liftA y id l i ^ 2) := fun i => by ring
    simp only [e]
    rw [← mul_sum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 4)]
    have h1 : |∑ i, liftA y id j i ^ 2 * liftA y id l i ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
      calc ∑ i, liftA y id j i ^ 2 * liftA y id l i ^ 2 ≤ ∑ i, liftA y id j i ^ 2 * 1 :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
              have := bl i; rw [← sq_abs]; nlinarith [abs_nonneg (liftA y id l i)]) (sq_nonneg _)
        _ ≤ 1 := by simpa using sj
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ t ^ 2 / 4)
    linarith

/-- Centres of the lift terms (regular pairs: reference means; others: 0). -/
def covKX (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (Reg : Finset (Fin p)) (j l : Fin p) : ℝ :=
  if j ∈ Reg ∧ l ∈ Reg then ∑ i, ∫ y, XrefRow x t j l i y ∂(ν : Measure ℝ) else 0
def covKY (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (Reg : Finset (Fin p)) (j l : Fin p) : ℝ :=
  if j ∈ Reg ∧ l ∈ Reg then ∑ i, ∫ y, YrefRow x t j l i y ∂(ν : Measure ℝ) else 0

/-- Centred row function of the reference lift terms. -/
def covF (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (Reg : Finset (Fin p)) (i : Fin n) (y : ℝ) : ℝ :=
  ∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then
    H j l * (m3c ν * (XrefRow x t j l i y - ∫ y, XrefRow x t j l i y ∂(ν : Measure ℝ)) +
      ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (YrefRow x t j l i y -
        ∫ y, YrefRow x t j l i y ∂(ν : Measure ℝ))) else 0

/-- Crude part (pairs with an irregular column). -/
def covCrude (ν : ProbabilityMeasure ℝ) (t : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (Reg : Finset (Fin p)) : ℝ :=
  ∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then 0 else
    |H j l| * (|m3c ν| * |t| + |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (t ^ 2 / 4))

/-- Pair row majorant. -/
def ζP (B : ℝ) (x : Rows n p) (j l : Fin p) (i : Fin n) : ℝ := B * (|colA x j i| + |colA x l i|)

/-- Coefficients of the pair linearization. -/
def covAρ (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t B μb : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (j l : Fin p) : ℝ :=
  |H j l| * (|m3c ν| * (3 * |t| * ∑ i, ζP B x j l i * (2 * (ζP B x j l i + μb)) ^ 2) +
    |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (t ^ 2 * ∑ i, ζP B x j l i * (2 * (ζP B x j l i + μb)) ^ 3))
def covAμ (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t B μb : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (j l : Fin p) : ℝ :=
  |H j l| * (|m3c ν| * (3 * |t| * ∑ i, 2 * (2 * (ζP B x j l i + μb)) ^ 2) +
    |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| * (t ^ 2 * ∑ i, 2 * (2 * (ζP B x j l i + μb)) ^ 3))

theorem lin_mono_sum {ζ : Fin n → ℝ} {ρ μ μb : ℝ} (hζ : ∀ i, 0 ≤ ζ i) (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ)
    (hμb : μ ≤ μb) (k : ℕ) :
    ∑ i, (ρ * ζ i + 2 * μ) * (2 * (ζ i + μ)) ^ k ≤
      ρ * ∑ i, ζ i * (2 * (ζ i + μb)) ^ k + μ * ∑ i, 2 * (2 * (ζ i + μb)) ^ k := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 : (2 * (ζ i + μ)) ^ k ≤ (2 * (ζ i + μb)) ^ k :=
    pow_le_pow_left₀ (by linarith [hζ i]) (by linarith) k
  have h0 : 0 ≤ ρ * ζ i + 2 * μ := by have := hζ i; positivity
  calc (ρ * ζ i + 2 * μ) * (2 * (ζ i + μ)) ^ k ≤ (ρ * ζ i + 2 * μ) * (2 * (ζ i + μb)) ^ k :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by ring

/-- **The lift-term part of `covLin`.** -/
theorem covLin2_le (ν : ProbabilityMeasure ℝ) (x : Rows n p) (w : Vec n) (t B μb : ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (Reg : Finset (Fin p)) (hn : 0 < n)
    (hw : ∀ i, |w i| ≤ B)
    (hD : ∀ j ∈ Reg, 0 < ∑ k, dev x k j ^ 2)
    (hg : ∀ j ∈ Reg, |quadQ (colA x j) w| + linW (colA x j) w ^ 2 / n ≤ 1 / 2)
    (hμ : ∀ j ∈ Reg, ∀ l ∈ Reg, μcol x w j + μcol x w l ≤ μb) :
    |∑ j, ∑ l, H j l * (m3c ν * (liftX (resample x w) t j l - covKX ν x t Reg j l) +
        ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (liftY (resample x w) t j l - covKY ν x t Reg j l))| ≤
      (∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then
          covAρ ν x t B μb H j l * (ρcol x w j + ρcol x w l) +
            covAμ ν x t B μb H j l * (μcol x w j + μcol x w l) else 0) +
        |∑ i, covF ν x t H Reg i (w i)| + covCrude ν t H Reg := by
  set m4 := (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1
  set Xs : Fin p → Fin p → ℝ := fun j l => ∑ i, XrefRow x t j l i (w i)
  set Ys : Fin p → Fin p → ℝ := fun j l => ∑ i, YrefRow x t j l i (w i)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw ⟨0, hn⟩)
  set lin : Fin p → Fin p → ℝ := fun j l =>
    H j l * (m3c ν * (liftX (resample x w) t j l - Xs j l) + m4 * (liftY (resample x w) t j l - Ys j l))
  set ref : Fin p → Fin p → ℝ := fun j l =>
    H j l * (m3c ν * (Xs j l - covKX ν x t Reg j l) + m4 * (Ys j l - covKY ν x t Reg j l))
  set crd : Fin p → Fin p → ℝ := fun j l =>
    H j l * (m3c ν * liftX (resample x w) t j l + m4 * liftY (resample x w) t j l)
  have key : ∀ j l, H j l * (m3c ν * (liftX (resample x w) t j l - covKX ν x t Reg j l) +
      m4 * (liftY (resample x w) t j l - covKY ν x t Reg j l)) =
      ((if j ∈ Reg ∧ l ∈ Reg then lin j l else 0) + (if j ∈ Reg ∧ l ∈ Reg then ref j l else 0)) +
        (if j ∈ Reg ∧ l ∈ Reg then 0 else crd j l) := fun j l => by
    by_cases h : j ∈ Reg ∧ l ∈ Reg
    · simp only [if_pos h, lin, ref, add_zero]; ring
    · simp only [if_neg h, zero_add, crd, covKX, covKY, sub_zero]
  simp only [key, sum_add_distrib]
  -- the reference part is a row sum
  have href : (∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then ref j l else 0) =
      ∑ i, covF ν x t H Reg i (w i) := by
    unfold covF
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : j ∈ Reg ∧ l ∈ Reg
    · simp only [if_pos h, ref, Xs, Ys, covKX, covKY]
      rw [← mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
    · simp only [if_neg h, sum_const_zero]
  rw [href]
  -- linear part
  have hlin : ∀ j l, (if j ∈ Reg ∧ l ∈ Reg then |lin j l| else 0) ≤
      (if j ∈ Reg ∧ l ∈ Reg then covAρ ν x t B μb H j l * (ρcol x w j + ρcol x w l) +
        covAμ ν x t B μb H j l * (μcol x w j + μcol x w l) else 0) := fun j l => by
    by_cases h : j ∈ Reg ∧ l ∈ Reg
    · rw [if_pos h, if_pos h]
      have hρj : 0 ≤ ρcol x w j := by unfold ρcol; positivity
      have hρl : 0 ≤ ρcol x w l := by unfold ρcol; positivity
      have hμj : 0 ≤ μcol x w j := abs_nonneg _
      have hμl : 0 ≤ μcol x w l := abs_nonneg _
      have hζ : ∀ i, 0 ≤ ζP B x j l i := fun i => by unfold ζP; positivity
      obtain ⟨LX, LY⟩ := liftXY_lin x w t j l hn (hD j h.1) (hD l h.2) (hg j h.1) (hg l h.2)
        (ζP B x j l) (μ := μcol x w j + μcol x w l) (ρ := ρcol x w j + ρcol x w l)
        (fun i => ⟨by
            unfold ζP; rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hB),
          by
            unfold ζP; rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hB)⟩)
        ⟨le_add_of_nonneg_right hμl, le_add_of_nonneg_left hμj⟩ ⟨by linarith, by linarith⟩
      have m2 := lin_mono_sum hζ (add_nonneg hρj hρl) (add_nonneg hμj hμl) (hμ j h.1 l h.2) 2
      have m3' := lin_mono_sum hζ (add_nonneg hρj hρl) (add_nonneg hμj hμl) (hμ j h.1 l h.2) 3
      simp only [lin]
      rw [abs_mul]
      unfold covAρ covAμ
      have hH := abs_nonneg (H j l)
      have h1 : |m3c ν * (liftX (resample x w) t j l - Xs j l) + m4 * (liftY (resample x w) t j l - Ys j l)| ≤
          |m3c ν| * (3 * |t| * ∑ i, (( ρcol x w j + ρcol x w l) * ζP B x j l i +
            2 * (μcol x w j + μcol x w l)) * (2 * (ζP B x j l i + (μcol x w j + μcol x w l))) ^ 2) +
          |m4| * (t ^ 2 * ∑ i, ((ρcol x w j + ρcol x w l) * ζP B x j l i +
            2 * (μcol x w j + μcol x w l)) * (2 * (ζP B x j l i + (μcol x w j + μcol x w l))) ^ 3) := by
        refine (abs_add _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left LX (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left LY (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 hH).trans (le_of_eq_of_le rfl ?_)
      have ht : 0 ≤ 3 * |t| := by positivity
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m2 ht) (abs_nonneg (m3c ν))
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m3' ht2) (abs_nonneg m4)
      have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hH
      refine this.trans (le_of_eq ?_)
      ring
    · rw [if_neg h, if_neg h]
  have hcrd : ∀ j l, |if j ∈ Reg ∧ l ∈ Reg then (0 : ℝ) else crd j l| ≤
      (if j ∈ Reg ∧ l ∈ Reg then 0 else
        |H j l| * (|m3c ν| * |t| + |m4| * (t ^ 2 / 4))) := fun j l => by
    by_cases h : j ∈ Reg ∧ l ∈ Reg
    · rw [if_pos h, if_pos h, abs_zero]
    · rw [if_neg h, if_neg h]
      obtain ⟨c1, c2⟩ := liftXY_crude (resample x w) t j l
      simp only [crd]
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left c2 (abs_nonneg _)
  refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add ?_ le_rfl)) ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_))
    refine le_trans ?_ (hlin j l)
    split_ifs <;> simp
  · unfold covCrude
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => hcrd j l))

end Section811
end OrdinaryWildThreeHalves
