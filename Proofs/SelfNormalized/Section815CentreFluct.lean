/-
  Outer W3: fluctuation of the third-order centre `covKX` of the parent around its population
  value, as a Lipschitz bound in absolute centred row averages.
-/
import SelfNormalized.Section815RhoLin
import SelfNormalized.Section814CovLin2

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

/-- `|1/(√p q) − 1| ≤ 5(|p−1| + |q−1|)` near `1`. -/
theorem inv_sqrt_mul_lip {p q : ℝ} (hp : |p - 1| ≤ 1 / 2) (hq : |q - 1| ≤ 1 / 2) :
    |1 / (sqrt p * q) - 1| ≤ 5 * (|p - 1| + |q - 1|) := by
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  have hp0 : 1 / 2 ≤ p := by linarith
  have hq0 : 1 / 2 ≤ q := by linarith
  have hs : sqrt (1 / 2) ≤ sqrt p := Real.sqrt_le_sqrt hp0
  have hs2 : (7 / 10 : ℝ) ≤ sqrt (1 / 2) := by
    rw [show (7 / 10 : ℝ) = sqrt ((7 / 10) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsp : 7 / 10 ≤ sqrt p := hs2.trans hs
  have hden : 7 / 20 ≤ sqrt p * q := by nlinarith
  have hden0 : 0 < sqrt p * q := by linarith
  -- |1 − √p| ≤ |1 − p|
  have h1 : |sqrt p - 1| ≤ |p - 1| := by
    have hsq : (sqrt p - 1) * (sqrt p + 1) = p - 1 := by
      rw [show (sqrt p - 1) * (sqrt p + 1) = sqrt p ^ 2 - 1 by ring, Real.sq_sqrt (by linarith)]
    have hpos : 1 ≤ sqrt p + 1 := by linarith [Real.sqrt_nonneg p]
    rw [← hsq, abs_mul, abs_of_pos (by linarith : (0:ℝ) < sqrt p + 1)]
    nlinarith [abs_nonneg (sqrt p - 1)]
  have hsp2 : sqrt p ≤ 3 / 2 := by
    have := abs_le.mp h1; linarith
  have e : 1 / (sqrt p * q) - 1 = (1 - sqrt p * q) / (sqrt p * q) := by field_simp
  rw [e, abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
  have e2 : 1 - sqrt p * q = (1 - sqrt p) + sqrt p * (1 - q) := by ring
  have h3 : |1 - sqrt p * q| ≤ |p - 1| + 3 / 2 * |q - 1| := by
    rw [e2]
    calc |(1 - sqrt p) + sqrt p * (1 - q)| ≤ |1 - sqrt p| + |sqrt p * (1 - q)| := abs_add _ _
      _ = |sqrt p - 1| + sqrt p * |q - 1| := by
          rw [abs_sub_comm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg p), abs_sub_comm 1 q]
      _ ≤ |p - 1| + 3 / 2 * |q - 1| := by
          gcongr
  nlinarith [abs_nonneg (p - 1), abs_nonneg (q - 1)]

/-- Sum of `dev_j dev_l²` in raw averages. -/
theorem dev_cube_sum {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p) :
    (∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n =
      (∑ i, x i j * x i l ^ 2) / n - ((∑ i, x i j) / n) * ((∑ i, x i l ^ 2) / n) -
        2 * ((∑ i, x i l) / n) * ((∑ i, x i j * x i l) / n) +
        2 * ((∑ i, x i j) / n) * ((∑ i, x i l) / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Section811.dev
  set mj := (∑ k, x k j) / n
  set ml := (∑ k, x k l) / n
  have e : ∀ i, (x i j - mj) * (x i l - ml) ^ 2 =
      x i j * x i l ^ 2 - mj * x i l ^ 2 - 2 * ml * (x i j * x i l) + ml ^ 2 * x i j +
        2 * mj * ml * x i l - mj * ml ^ 2 := fun i => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmj : (∑ i, x i j) = n * mj := by simp only [mj]; field_simp
  have hml : (∑ i, x i l) = n * ml := by simp only [ml]; field_simp
  rw [hmj, hml]
  field_simp
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
  ring

theorem dev_sq_sum {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j : Fin p) :
    (∑ i, Section811.dev x i j ^ 2) / n = (∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2 := by
  have e := Q0_avg hn x j j
  unfold Section811.Q0 at e
  have s1 : ∀ i, Section811.dev x i j * Section811.dev x i j = Section811.dev x i j ^ 2 :=
    fun i => by ring
  have s2 : ∀ i, x i j * x i j = x i j ^ 2 := fun i => by ring
  simp only [s1, s2] at e
  rw [e]; ring

/-- **The third-order normalized sum in averages.** -/
theorem colA_cube_eq {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p)
    (hDj : 0 < ∑ i, Section811.dev x i j ^ 2) (hDl : 0 < ∑ i, Section811.dev x i l ^ 2) :
    ∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 =
      ((∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n) /
        (sqrt n * (sqrt ((∑ i, Section811.dev x i j ^ 2) / n) *
          ((∑ i, Section811.dev x i l ^ 2) / n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Section811.colA
  have hsl : sqrt (∑ k, Section811.dev x k l ^ 2) ^ 2 = ∑ k, Section811.dev x k l ^ 2 :=
    Real.sq_sqrt hDl.le
  have e : ∀ i, Section811.dev x i j / sqrt (∑ k, Section811.dev x k j ^ 2) *
      (Section811.dev x i l / sqrt (∑ k, Section811.dev x k l ^ 2)) ^ 2 =
      (Section811.dev x i j * Section811.dev x i l ^ 2) /
        (sqrt (∑ k, Section811.dev x k j ^ 2) * ∑ k, Section811.dev x k l ^ 2) := fun i => by
    rw [div_pow, hsl]; field_simp
  simp_rw [e, ← Finset.sum_div]
  rw [Real.sqrt_div' _ hn0.le]
  have hsn : sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsj : sqrt (∑ k, Section811.dev x k j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hDj).ne'
  have hsn2 : sqrt (n : ℝ) * sqrt n = n := Real.mul_self_sqrt hn0.le
  field_simp
  rw [← hsn2]; ring

/-- **Fluctuation of the third-order normalized sum.** With `c` the population moment
`E y_j y_l²`, on the event that the averages are near their population values. -/
theorem colA_cube_fluct {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p) {c Tm : ℝ}
    (hTm : 0 ≤ Tm)
    (hmj : |(∑ i, x i j) / n| ≤ 1 / 8) (hml : |(∑ i, x i l) / n| ≤ 1 / 8)
    (hPj : |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 4) (hPl : |(∑ i, x i l ^ 2) / n - 1| ≤ 1 / 4)
    (hA2 : |(∑ i, x i j * x i l) / n| ≤ 2)
    (hT : |(∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n| ≤ Tm) :
    sqrt n * |∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 - c / sqrt n| ≤
      |(∑ i, x i j * x i l ^ 2) / n - c| + 4 * |(∑ i, x i j) / n| + 4 * |(∑ i, x i l) / n| +
        5 * Tm * (|(∑ i, x i j ^ 2) / n - 1| + |(∑ i, x i j) / n| +
          (|(∑ i, x i l ^ 2) / n - 1| + |(∑ i, x i l) / n|)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  set mj := (∑ i, x i j) / n
  set ml := (∑ i, x i l) / n
  set Pj := (∑ i, x i j ^ 2) / n
  set Pl := (∑ i, x i l ^ 2) / n
  set A2 := (∑ i, x i j * x i l) / n
  set A3 := (∑ i, x i j * x i l ^ 2) / n
  set T := (∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n
  have hpj := dev_sq_sum hn x j
  have hpl := dev_sq_sum hn x l
  set pj := (∑ i, Section811.dev x i j ^ 2) / n
  set pl := (∑ i, Section811.dev x i l ^ 2) / n
  have hmj' := abs_le.mp hmj
  have hml' := abs_le.mp hml
  have hmj2 : mj ^ 2 ≤ |mj| := by
    rw [← sq_abs, sq]
    have := mul_le_mul_of_nonneg_right (hmj.trans (by norm_num : (1:ℝ)/8 ≤ 1)) (abs_nonneg mj)
    linarith
  have hml2 : ml ^ 2 ≤ |ml| := by
    rw [← sq_abs, sq]
    have := mul_le_mul_of_nonneg_right (hml.trans (by norm_num : (1:ℝ)/8 ≤ 1)) (abs_nonneg ml)
    linarith
  have hpj1 : |pj - 1| ≤ |Pj - 1| + |mj| := by
    rw [hpj, show Pj - mj ^ 2 - 1 = (Pj - 1) - mj ^ 2 by ring]
    refine (abs_sub (Pj - 1) (mj ^ 2)).trans ?_
    rw [abs_of_nonneg (sq_nonneg mj)]; linarith
  have hpl1 : |pl - 1| ≤ |Pl - 1| + |ml| := by
    rw [hpl, show Pl - ml ^ 2 - 1 = (Pl - 1) - ml ^ 2 by ring]
    refine (abs_sub (Pl - 1) (ml ^ 2)).trans ?_
    rw [abs_of_nonneg (sq_nonneg ml)]; linarith
  have hpj2 : |pj - 1| ≤ 1 / 2 := by
    have := abs_nonneg mj; linarith
  have hpl2 : |pl - 1| ≤ 1 / 2 := by
    have := abs_nonneg ml; linarith
  have hDj : 0 < ∑ i, Section811.dev x i j ^ 2 := by
    have : 0 < pj := by have := abs_le.mp hpj2; linarith
    simp only [pj] at this; exact (div_pos_iff_of_pos_right hn0).mp this
  have hDl : 0 < ∑ i, Section811.dev x i l ^ 2 := by
    have : 0 < pl := by have := abs_le.mp hpl2; linarith
    simp only [pl] at this; exact (div_pos_iff_of_pos_right hn0).mp this
  rw [colA_cube_eq hn x j l hDj hDl]
  have hpj0 : 0 < pj := by have := abs_le.mp hpj2; linarith
  have hpl0 : 0 < pl := by have := abs_le.mp hpl2; linarith
  have hden : 0 < sqrt pj * pl := mul_pos (Real.sqrt_pos.mpr hpj0) hpl0
  have e : T / (sqrt n * (sqrt pj * pl)) - c / sqrt n =
      (T * (1 / (sqrt pj * pl) - 1) + (T - c)) / sqrt n := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hsn, mul_div_cancel₀ _ hsn.ne']
  have hlip := inv_sqrt_mul_lip hpj2 hpl2
  -- |T − c| via raw averages
  have hTe : T = A3 - mj * Pl - 2 * ml * A2 + 2 * mj * ml ^ 2 := dev_cube_sum hn x j l
  have hPl2 : Pl ≤ 2 := by have := abs_le.mp hPl; linarith
  have hPl0 : 0 ≤ Pl := by have := abs_le.mp hPl; linarith
  have hTc : |T - c| ≤ |A3 - c| + 4 * |mj| + 4 * |ml| := by
    rw [hTe]
    have e2 : A3 - mj * Pl - 2 * ml * A2 + 2 * mj * ml ^ 2 - c =
        (A3 - c) - mj * Pl - 2 * ml * A2 + 2 * mj * ml ^ 2 := by ring
    rw [e2]
    have t1 : |mj * Pl| ≤ 2 * |mj| := by
      rw [abs_mul, abs_of_nonneg hPl0, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hPl2 (abs_nonneg mj)
    have t2 : |2 * ml * A2| ≤ 4 * |ml| := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left hA2 (abs_nonneg ml)
      linarith
    have t3 : |2 * mj * ml ^ 2| ≤ 2 * |mj| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ml), abs_two]
      have h1 : ml ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg ml) (hml.trans (by norm_num))
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg mj)
      linarith
    calc |(A3 - c) - mj * Pl - 2 * ml * A2 + 2 * mj * ml ^ 2|
        ≤ |(A3 - c) - mj * Pl - 2 * ml * A2| + |2 * mj * ml ^ 2| := abs_add _ _
      _ ≤ |(A3 - c) - mj * Pl| + |2 * ml * A2| + |2 * mj * ml ^ 2| := by
          gcongr; exact abs_sub _ _
      _ ≤ |A3 - c| + |mj * Pl| + |2 * ml * A2| + |2 * mj * ml ^ 2| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  calc |T * (1 / (sqrt pj * pl) - 1) + (T - c)|
      ≤ |T| * |1 / (sqrt pj * pl) - 1| + |T - c| := by
        rw [← abs_mul]; exact abs_add _ _
    _ ≤ Tm * (5 * (|pj - 1| + |pl - 1|)) + (|A3 - c| + 4 * |mj| + 4 * |ml|) :=
        add_le_add (mul_le_mul hT hlip (abs_nonneg _) hTm) hTc
    _ ≤ _ := by
        have h5 := add_le_add hpj1 hpl1
        have : Tm * (5 * (|pj - 1| + |pl - 1|)) ≤
            5 * Tm * (|Pj - 1| + |mj| + (|Pl - 1| + |ml|)) := by
          rw [show 5 * Tm * (|Pj - 1| + |mj| + (|Pl - 1| + |ml|)) =
            Tm * (5 * (|Pj - 1| + |mj| + (|Pl - 1| + |ml|))) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) hTm
        linarith

theorem covKX_eq {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ)
    (Reg : Finset (Fin p)) (j l : Fin p) (h : j ∈ Reg ∧ l ∈ Reg) :
    Section811.covKX ν x t Reg j l = -t / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
        ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2) := by
  unfold Section811.covKX
  rw [if_pos h, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Section811.XrefRow
  have e : (fun y : ℝ => -t / 2 * ((y * Section811.colA x j i) * (y * Section811.colA x l i) ^ 2 +
      (y * Section811.colA x j i) ^ 2 * (y * Section811.colA x l i))) =
      fun y => (-t / 2 * (Section811.colA x j i * Section811.colA x l i ^ 2 +
        Section811.colA x l i * Section811.colA x j i ^ 2)) * y ^ 3 := by
    funext y; ring
  rw [e, integral_const_mul]; ring

/-- **Fluctuation of the third-order centre.** -/
theorem covKX_fluct {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ)
    (Reg : Finset (Fin p)) (j l : Fin p) (h : j ∈ Reg ∧ l ∈ Reg) (hn : 0 < n) {c₁ c₂ Tm : ℝ}
    (hTm : 0 ≤ Tm)
    (hmj : |(∑ i, x i j) / n| ≤ 1 / 8) (hml : |(∑ i, x i l) / n| ≤ 1 / 8)
    (hPj : |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 4) (hPl : |(∑ i, x i l ^ 2) / n - 1| ≤ 1 / 4)
    (hA2 : |(∑ i, x i j * x i l) / n| ≤ 2) (hA2' : |(∑ i, x i l * x i j) / n| ≤ 2)
    (hT1 : |(∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n| ≤ Tm)
    (hT2 : |(∑ i, Section811.dev x i l * Section811.dev x i j ^ 2) / n| ≤ Tm) :
    sqrt n * |Section811.covKX ν x t Reg j l -
        -t / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * ((c₁ + c₂) / sqrt n)| ≤
      |t| / 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| *
        ((|(∑ i, x i j * x i l ^ 2) / n - c₁| + 4 * |(∑ i, x i j) / n| + 4 * |(∑ i, x i l) / n| +
          5 * Tm * (|(∑ i, x i j ^ 2) / n - 1| + |(∑ i, x i j) / n| +
            (|(∑ i, x i l ^ 2) / n - 1| + |(∑ i, x i l) / n|))) +
        (|(∑ i, x i l * x i j ^ 2) / n - c₂| + 4 * |(∑ i, x i l) / n| + 4 * |(∑ i, x i j) / n| +
          5 * Tm * (|(∑ i, x i l ^ 2) / n - 1| + |(∑ i, x i l) / n| +
            (|(∑ i, x i j ^ 2) / n - 1| + |(∑ i, x i j) / n|)))) := by
  have f1 := colA_cube_fluct hn x j l (c := c₁) hTm hmj hml hPj hPl hA2 hT1
  have f2 := colA_cube_fluct hn x l j (c := c₂) hTm hml hmj hPl hPj hA2' hT2
  rw [covKX_eq ν x t Reg j l h]
  have e : -t / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
        ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2) -
      -t / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * ((c₁ + c₂) / sqrt n) =
      -t / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
        ((∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 - c₁ / sqrt n) +
          (∑ i, Section811.colA x l i * Section811.colA x j i ^ 2 - c₂ / sqrt n)) := by ring
  rw [e, abs_mul, abs_mul, abs_div, abs_neg, abs_two]
  have hs0 : 0 ≤ sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hk : 0 ≤ |t| / 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| := by positivity
  have tri := abs_add (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 - c₁ / sqrt n)
    (∑ i, Section811.colA x l i * Section811.colA x j i ^ 2 - c₂ / sqrt n)
  calc sqrt n * (|t| / 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| *
        |∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 - c₁ / sqrt n +
          (∑ i, Section811.colA x l i * Section811.colA x j i ^ 2 - c₂ / sqrt n)|)
      = |t| / 2 * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| * (sqrt n *
        |∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 - c₁ / sqrt n +
          (∑ i, Section811.colA x l i * Section811.colA x j i ^ 2 - c₂ / sqrt n)|) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hk
        have := mul_le_mul_of_nonneg_left tri hs0
        linarith

/-- `|1/√a − 1| ≤ |a − 1|` for `a ≥ 1/2`. -/
theorem inv_sqrt_lip1 {a : ℝ} (ha : 1 / 2 ≤ a) : |1 / sqrt a - 1| ≤ |a - 1| := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < sqrt a := Real.sqrt_pos.mpr ha0
  have hs7 : 7 / 10 ≤ sqrt a := by
    have h1 : sqrt (1 / 2) ≤ sqrt a := Real.sqrt_le_sqrt ha
    have h2 : (7 / 10 : ℝ) ≤ sqrt (1 / 2) := by
      rw [show (7 / 10 : ℝ) = sqrt ((7 / 10) ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hsq : sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have e : 1 / sqrt a - 1 = -(a - 1) / (sqrt a * (sqrt a + 1)) := by
    field_simp
    nlinarith [hsq]
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < sqrt a * (sqrt a + 1)),
    div_le_iff₀ (by positivity)]
  have : 1 ≤ sqrt a * (sqrt a + 1) := by nlinarith
  nlinarith [abs_nonneg (a - 1)]

/-- Average of a triple product of deviations, in raw averages. -/
theorem dev_tri_sum {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l m : Fin p) :
    (∑ i, Section811.dev x i j * Section811.dev x i l * Section811.dev x i m) / n =
      (∑ i, x i j * x i l * x i m) / n - ((∑ i, x i j) / n) * ((∑ i, x i l * x i m) / n) -
        ((∑ i, x i l) / n) * ((∑ i, x i j * x i m) / n) -
        ((∑ i, x i m) / n) * ((∑ i, x i j * x i l) / n) +
        2 * ((∑ i, x i j) / n) * ((∑ i, x i l) / n) * ((∑ i, x i m) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Section811.dev
  set mj := (∑ k, x k j) / n
  set ml := (∑ k, x k l) / n
  set mm := (∑ k, x k m) / n
  have e : ∀ i, (x i j - mj) * (x i l - ml) * (x i m - mm) =
      x i j * x i l * x i m - mj * (x i l * x i m) - ml * (x i j * x i m) - mm * (x i j * x i l) +
        (ml * mm) * x i j + (mj * mm) * x i l + (mj * ml) * x i m - mj * ml * mm := fun i => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmj : (∑ i, x i j) = n * mj := by simp only [mj]; field_simp
  have hml : (∑ i, x i l) = n * ml := by simp only [ml]; field_simp
  have hmm : (∑ i, x i m) = n * mm := by simp only [mm]; field_simp
  rw [hmj, hml, hmm]
  field_simp
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
  ring

theorem colA_tri_eq {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l m : Fin p)
    (hDj : 0 < ∑ i, Section811.dev x i j ^ 2) (hDl : 0 < ∑ i, Section811.dev x i l ^ 2)
    (hDm : 0 < ∑ i, Section811.dev x i m ^ 2) :
    ∑ i, Section811.colA x j i * Section811.colA x l i * Section811.colA x m i =
      ((∑ i, Section811.dev x i j * Section811.dev x i l * Section811.dev x i m) / n) /
        (sqrt n * (sqrt ((∑ i, Section811.dev x i j ^ 2) / n) *
          sqrt ((∑ i, Section811.dev x i l ^ 2) / n) * sqrt ((∑ i, Section811.dev x i m ^ 2) / n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Section811.colA
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  rw [Real.sqrt_div' _ hn0.le, Real.sqrt_div' _ hn0.le, Real.sqrt_div' _ hn0.le]
  have hsn : sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsj : sqrt (∑ k, Section811.dev x k j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hDj).ne'
  have hsl : sqrt (∑ k, Section811.dev x k l ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hDl).ne'
  have hsm : sqrt (∑ k, Section811.dev x k m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hDm).ne'
  have hsn2 : sqrt (n : ℝ) * sqrt n = n := Real.mul_self_sqrt hn0.le
  field_simp
  rw [← hsn2]; ring

/-- `|xyz − 1|` from the three factors. -/
theorem prod3_near_one {x y z : ℝ} (hy : |y| ≤ 3 / 2) (hz : |z| ≤ 3 / 2) :
    |x * y * z - 1| ≤ 9 / 4 * |x - 1| + 3 / 2 * |y - 1| + |z - 1| := by
  have e : x * y * z - 1 = (x - 1) * (y * z) + (y - 1) * z + (z - 1) := by ring
  rw [e]
  have h1 : |(x - 1) * (y * z)| ≤ 9 / 4 * |x - 1| := by
    rw [abs_mul, abs_mul]
    have : |y| * |z| ≤ 9 / 4 := by
      have := mul_le_mul hy hz (abs_nonneg _) (by norm_num); linarith
    nlinarith [abs_nonneg (x - 1)]
  have h2 : |(y - 1) * z| ≤ 3 / 2 * |y - 1| := by
    rw [abs_mul]; nlinarith [abs_nonneg (y - 1)]
  have := abs_add ((x - 1) * (y * z) + (y - 1) * z) (z - 1)
  have := abs_add ((x - 1) * (y * z)) ((y - 1) * z)
  linarith

/-- **Fluctuation of a normalized cubic sum over three columns.** -/
theorem colA_tri_fluct {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l m : Fin p) {c Tm : ℝ}
    (hTm : 0 ≤ Tm)
    (hmj : |(∑ i, x i j) / n| ≤ 1 / 8) (hml : |(∑ i, x i l) / n| ≤ 1 / 8)
    (hmm : |(∑ i, x i m) / n| ≤ 1 / 8)
    (hPj : |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 4) (hPl : |(∑ i, x i l ^ 2) / n - 1| ≤ 1 / 4)
    (hPm : |(∑ i, x i m ^ 2) / n - 1| ≤ 1 / 4)
    (hAlm : |(∑ i, x i l * x i m) / n| ≤ 2) (hAjm : |(∑ i, x i j * x i m) / n| ≤ 2)
    (hAjl : |(∑ i, x i j * x i l) / n| ≤ 2)
    (hT : |(∑ i, Section811.dev x i j * Section811.dev x i l * Section811.dev x i m) / n| ≤ Tm) :
    sqrt n * |∑ i, Section811.colA x j i * Section811.colA x l i * Section811.colA x m i -
        c / sqrt n| ≤
      |(∑ i, x i j * x i l * x i m) / n - c| +
        3 * (|(∑ i, x i j) / n| + |(∑ i, x i l) / n| + |(∑ i, x i m) / n|) +
        3 * Tm * ((|(∑ i, x i j ^ 2) / n - 1| + |(∑ i, x i j) / n|) +
          (|(∑ i, x i l ^ 2) / n - 1| + |(∑ i, x i l) / n|) +
          (|(∑ i, x i m ^ 2) / n - 1| + |(∑ i, x i m) / n|)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  -- column variance factors
  have pfac : ∀ k : Fin p, |(∑ i, x i k) / n| ≤ 1 / 8 → |(∑ i, x i k ^ 2) / n - 1| ≤ 1 / 4 →
      0 < ∑ i, Section811.dev x i k ^ 2 ∧
      |(∑ i, Section811.dev x i k ^ 2) / n - 1| ≤ |(∑ i, x i k ^ 2) / n - 1| + |(∑ i, x i k) / n| ∧
      |(∑ i, Section811.dev x i k ^ 2) / n - 1| ≤ 1 / 2 := by
    intro k hmk hPk
    have e := dev_sq_sum hn x k
    have hm2 : ((∑ i, x i k) / n) ^ 2 ≤ |(∑ i, x i k) / n| := by
      rw [← sq_abs, sq]
      have := mul_le_mul_of_nonneg_right (hmk.trans (by norm_num : (1:ℝ)/8 ≤ 1)) (abs_nonneg ((∑ i, x i k) / n))
      linarith
    have h1 : |(∑ i, Section811.dev x i k ^ 2) / n - 1| ≤
        |(∑ i, x i k ^ 2) / n - 1| + |(∑ i, x i k) / n| := by
      rw [e, show (∑ i, x i k ^ 2) / n - ((∑ i, x i k) / n) ^ 2 - 1 =
        ((∑ i, x i k ^ 2) / n - 1) - ((∑ i, x i k) / n) ^ 2 by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg ((∑ i, x i k) / n))]; linarith
    have h2 : |(∑ i, Section811.dev x i k ^ 2) / n - 1| ≤ 1 / 2 := by
      have := abs_nonneg ((∑ i, x i k) / n); linarith
    refine ⟨?_, h1, h2⟩
    have : 0 < (∑ i, Section811.dev x i k ^ 2) / n := by have := abs_le.mp h2; linarith
    exact (div_pos_iff_of_pos_right hn0).mp this
  obtain ⟨hDj, hpj1, hpj2⟩ := pfac j hmj hPj
  obtain ⟨hDl, hpl1, hpl2⟩ := pfac l hml hPl
  obtain ⟨hDm, hpm1, hpm2⟩ := pfac m hmm hPm
  rw [colA_tri_eq hn x j l m hDj hDl hDm]
  set T := (∑ i, Section811.dev x i j * Section811.dev x i l * Section811.dev x i m) / n
  set pj := (∑ i, Section811.dev x i j ^ 2) / n
  set pl := (∑ i, Section811.dev x i l ^ 2) / n
  set pm := (∑ i, Section811.dev x i m ^ 2) / n
  have pos : ∀ q : ℝ, |q - 1| ≤ 1 / 2 → 1 / 2 ≤ q ∧ 0 < sqrt q := fun q hq => by
    have := abs_le.mp hq
    exact ⟨by linarith, Real.sqrt_pos.mpr (by linarith)⟩
  obtain ⟨hpj0, hsj⟩ := pos pj hpj2
  obtain ⟨hpl0, hsl⟩ := pos pl hpl2
  obtain ⟨hpm0, hsm⟩ := pos pm hpm2
  have hden : 0 < sqrt pj * sqrt pl * sqrt pm := by positivity
  have e : T / (sqrt n * (sqrt pj * sqrt pl * sqrt pm)) - c / sqrt n =
      (T * (1 / sqrt pj * (1 / sqrt pl) * (1 / sqrt pm) - 1) + (T - c)) / sqrt n := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hsn, mul_div_cancel₀ _ hsn.ne']
  have ij := inv_sqrt_lip1 hpj0
  have il := inv_sqrt_lip1 hpl0
  have im := inv_sqrt_lip1 hpm0
  have b15 : ∀ q : ℝ, |1 / sqrt q - 1| ≤ |q - 1| → |q - 1| ≤ 1 / 2 → |1 / sqrt q| ≤ 3 / 2 :=
    fun q h1 h2 => by
      have := abs_sub_abs_le_abs_sub (1 / sqrt q) 1
      rw [abs_one] at this; linarith
  have hprod := prod3_near_one (x := 1 / sqrt pj) (b15 pl il hpl2) (b15 pm im hpm2)
  have hlip : |1 / sqrt pj * (1 / sqrt pl) * (1 / sqrt pm) - 1| ≤
      3 * (|pj - 1| + |pl - 1| + |pm - 1|) := by
    refine hprod.trans ?_
    have := abs_nonneg (pj - 1); have := abs_nonneg (pl - 1); have := abs_nonneg (pm - 1)
    linarith [ij, il, im]
  -- |T − c|
  have hTe : T = _ := dev_tri_sum hn x j l m
  set mj := (∑ i, x i j) / n
  set ml := (∑ i, x i l) / n
  set mm := (∑ i, x i m) / n
  set A3 := (∑ i, x i j * x i l * x i m) / n
  set Alm := (∑ i, x i l * x i m) / n
  set Ajm := (∑ i, x i j * x i m) / n
  set Ajl := (∑ i, x i j * x i l) / n
  have hTc : |T - c| ≤ |A3 - c| + 3 * (|mj| + |ml| + |mm|) := by
    rw [hTe]
    have e2 : A3 - mj * Alm - ml * Ajm - mm * Ajl + 2 * mj * ml * mm - c =
        (A3 - c) - mj * Alm - ml * Ajm - mm * Ajl + 2 * mj * ml * mm := by ring
    rw [e2]
    have t1 : |mj * Alm| ≤ 2 * |mj| := by
      rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hAlm (abs_nonneg _)
    have t2 : |ml * Ajm| ≤ 2 * |ml| := by
      rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hAjm (abs_nonneg _)
    have t3 : |mm * Ajl| ≤ 2 * |mm| := by
      rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hAjl (abs_nonneg _)
    have t4 : |2 * mj * ml * mm| ≤ |mj| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have h1 : |ml| * |mm| ≤ 1 / 64 := by
        have := mul_le_mul hml hmm (abs_nonneg _) (by norm_num); linarith
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg mj)
      have := abs_nonneg mj
      linarith
    have a1 := abs_add ((A3 - c) - mj * Alm - ml * Ajm - mm * Ajl) (2 * mj * ml * mm)
    have a2 := abs_sub ((A3 - c) - mj * Alm - ml * Ajm) (mm * Ajl)
    have a3 := abs_sub ((A3 - c) - mj * Alm) (ml * Ajm)
    have a4 := abs_sub (A3 - c) (mj * Alm)
    have := abs_nonneg ml; have := abs_nonneg mm
    linarith
  calc |T * (1 / sqrt pj * (1 / sqrt pl) * (1 / sqrt pm) - 1) + (T - c)|
      ≤ |T| * |1 / sqrt pj * (1 / sqrt pl) * (1 / sqrt pm) - 1| + |T - c| := by
        rw [← abs_mul]; exact abs_add _ _
    _ ≤ Tm * (3 * (|pj - 1| + |pl - 1| + |pm - 1|)) + (|A3 - c| + 3 * (|mj| + |ml| + |mm|)) :=
        add_le_add (mul_le_mul hT hlip (abs_nonneg _) hTm) hTc
    _ ≤ _ := by
        have h5 : |pj - 1| + |pl - 1| + |pm - 1| ≤
            (|(∑ i, x i j ^ 2) / n - 1| + |mj|) + (|(∑ i, x i l ^ 2) / n - 1| + |ml|) +
              (|(∑ i, x i m ^ 2) / n - 1| + |mm|) := by linarith
        have := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 3 * Tm)
        linarith

end Section813
end OrdinaryWildThreeHalves
