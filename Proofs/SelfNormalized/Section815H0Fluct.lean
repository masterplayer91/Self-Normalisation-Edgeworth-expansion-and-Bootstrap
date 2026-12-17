/-
  The centre `w3H0` of the inner linearization at the parent: population value, linear row
  average, and fluctuation widths.
-/
import SelfNormalized.Section815KappaE

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n p : ℕ}

/-- Weights of `covKX_fluct`. -/
def covXW (j l : Fin p) (t m3 Tm : ℝ) (n : ℕ) : AvgW p :=
  (((((((((AvgW.s3 j l l 1).add (AvgW.s3 l j j 1)).add (AvgW.s1 j 8)).add (AvgW.s1 l 8)).add
    (AvgW.sq j (10 * Tm))).add (AvgW.s1 j (10 * Tm))).add (AvgW.sq l (10 * Tm))).add
    (AvgW.s1 l (10 * Tm)))).smul (|t| / 2 * |m3| / sqrt n)

theorem covXW_nonneg (j l : Fin p) (t m3 : ℝ) {Tm : ℝ} (hTm : 0 ≤ Tm) (n : ℕ) :
    (covXW j l t m3 Tm n).Nonneg := by
  have h : (0:ℝ) ≤ 10 * Tm := by positivity
  unfold covXW
  refine AvgW.smul_nonneg' ?_ (by positivity)
  exact AvgW.add_nonneg' (AvgW.add_nonneg' (AvgW.add_nonneg' (AvgW.add_nonneg' (AvgW.add_nonneg'
    (AvgW.add_nonneg' (AvgW.add_nonneg' (AvgW.s3_nonneg _ _ _ zero_le_one) (AvgW.s3_nonneg _ _ _ zero_le_one))
    (AvgW.s1_nonneg _ (by norm_num))) (AvgW.s1_nonneg _ (by norm_num))) (AvgW.sq_nonneg' _ h))
    (AvgW.s1_nonneg _ h)) (AvgW.sq_nonneg' _ h)) (AvgW.s1_nonneg _ h)

theorem covKX_avgW (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (Reg : Finset (Fin p))
    (j l : Fin p) (h : j ∈ Reg ∧ l ∈ Reg) (hn : 0 < n) (c3 : Fin p → Fin p → Fin p → ℝ)
    (R : Fin p → Fin p → ℝ) {Tm : ℝ} (hTm : 0 ≤ Tm)
    (hmj : |(∑ i, x i j) / n| ≤ 1 / 8) (hml : |(∑ i, x i l) / n| ≤ 1 / 8)
    (hPj : |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 4) (hPl : |(∑ i, x i l ^ 2) / n - 1| ≤ 1 / 4)
    (hA2 : |(∑ i, x i j * x i l) / n| ≤ 2) (hA2' : |(∑ i, x i l * x i j) / n| ≤ 2)
    (hT1 : |(∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n| ≤ Tm)
    (hT2 : |(∑ i, Section811.dev x i l * Section811.dev x i j ^ 2) / n| ≤ Tm) :
    |Section811.covKX ν x t Reg j l -
        -t / 2 * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * ((c3 j l l + c3 l j j) / sqrt n)| ≤
      (covXW j l t (∫ w, w ^ 3 ∂(ν : Measure ℝ)) Tm n).eval c3 R x := by
  have hsn : 0 < sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have f := covKX_fluct ν x t Reg j l h hn (c₁ := c3 j l l) (c₂ := c3 l j j) hTm hmj hml hPj hPl
    hA2 hA2' hT1 hT2
  have e1 : ∀ a b : Fin p, (∑ i, x i a * x i b ^ 2) = ∑ i, x i a * x i b * x i b := fun a b =>
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e1] at f
  unfold covXW
  rw [AvgW.eval_smul]
  simp only [AvgW.eval_add, AvgW.eval_s3, AvgW.eval_s1, AvgW.eval_sq]
  rw [mul_comm, ← le_div_iff₀ hsn] at f
  refine f.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, mul_div_right_comm]
  congr 1
  ring

/-- Linear part of the parent correlation in row averages. -/
def linRho (x : Rows n p) (R : Fin p → Fin p → ℝ) (j l : Fin p) : ℝ :=
  ((∑ i, x i j * x i l) / n - R j l) - R j l * (((∑ i, x i j ^ 2) / n - 1) + ((∑ i, x i l ^ 2) / n - 1)) / 2

/-- Quadratic remainder of the parent correlation. -/
def quadRho (x : Rows n p) (R : Fin p → Fin p → ℝ) (j l : Fin p) : ℝ :=
  192 * (((∑ i, x i j * x i l) / n - R j l) ^ 2 + ((∑ i, x i j ^ 2) / n - 1) ^ 2 +
    ((∑ i, x i l ^ 2) / n - 1) ^ 2) + 400 * (((∑ i, x i j) / n) ^ 2 + ((∑ i, x i l) / n) ^ 2)

/-- Population value of `w3H0` (skewness one). -/
def w3H0pop (c3 : Fin p → Fin p → Fin p → ℝ) (t : ℝ) (Reg : Finset (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) (n : ℕ) : ℝ :=
  (∑ j, ∑ l, H j l * (if j ∈ Reg ∧ l ∈ Reg then -t / 2 * ((c3 j l l + c3 l j j) / sqrt n) else 0)) / 2

/-- **The parent centre `w3H0`: population value + linear average + widths.** -/
theorem w3H0_fluct (ν : ProbabilityMeasure ℝ) (hm3 : (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1)
    (hm4 : 0 ≤ ∫ w, w ^ 4 ∂(ν : Measure ℝ))
    (x : Rows n p) (hn : 0 < n) (t : ℝ) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    (R : Fin p → Fin p → ℝ) (c3 : Fin p → Fin p → Fin p → ℝ) {Tm : ℝ} (hTm : 0 ≤ Tm)
    (hR : ∀ j l, |R j l| ≤ 1)
    (hlin : ∀ j l, |(∑ i, x i j) / n| ≤ 1 ∧
      |Section811.Q0 x j l / n - R j l| ≤ 1 / 12 ∧ |Section811.Q0 x j j / n - 1| ≤ 1 / 12)
    (hreg : ∀ j ∈ Reg, ∀ l ∈ Reg, |(∑ i, x i j) / n| ≤ 1 / 8 ∧ |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 4 ∧
      |(∑ i, x i j * x i l) / n| ≤ 2 ∧
      |(∑ i, Section811.dev x i j * Section811.dev x i l ^ 2) / n| ≤ Tm) :
    |Section811.w3H0 ν x R H (Section811.covKX ν x t Reg) (Section811.covKY ν x t Reg) -
        w3H0pop c3 t Reg H n - (∑ j, ∑ l, H j l * linRho x R j l) / 2| ≤
      (∑ j, ∑ l, |H j l| * quadRho x R j l) / 2 +
      (AvgW.fsum (univ ×ˢ univ) fun jl : Fin p × Fin p =>
        if jl.1 ∈ Reg ∧ jl.2 ∈ Reg then (covXW jl.1 jl.2 t 1 Tm n).smul (|H jl.1 jl.2| / 2)
        else AvgW.zero).eval c3 R x +
      (∑ j, ∑ l, |H j l| * (|(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| *
        (t ^ 2 / 4 * (∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l))) / 2 := by
  classical
  rw [AvgW.eval_fsum, Finset.sum_product]
  unfold Section811.w3H0 w3H0pop
  rw [hm3]
  have key : ∀ j l, |H j l * (Section811.rho0 x j l - R j l + 1 * Section811.covKX ν x t Reg j l +
      ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * Section811.covKY ν x t Reg j l) -
      H j l * (if j ∈ Reg ∧ l ∈ Reg then -t / 2 * ((c3 j l l + c3 l j j) / sqrt n) else 0) -
      H j l * linRho x R j l| ≤
      |H j l| * quadRho x R j l + 2 * (if j ∈ Reg ∧ l ∈ Reg then
        (covXW j l t 1 Tm n).smul (|H j l| / 2) else AvgW.zero).eval c3 R x +
      |H j l| * (|(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| *
        (t ^ 2 / 4 * (∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l)) := by
    intro j l
    have hr := rho0_lin hn x j l (hR j l) (hlin j l).1 (hlin l j).1 (hlin j l).2.1 (hlin j l).2.2
      (hlin l l).2.2
    have hY : |Section811.covKY ν x t Reg j l| ≤ t ^ 2 / 4 * (∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l := by
      by_cases h : j ∈ Reg ∧ l ∈ Reg
      · rw [covKY_eq ν x t Reg j l h, abs_of_nonneg (by have := P4_nonneg x j l; positivity)]
      · unfold Section811.covKY; rw [if_neg h, abs_zero]; have := P4_nonneg x j l; positivity
    have hX : |Section811.covKX ν x t Reg j l -
        (if j ∈ Reg ∧ l ∈ Reg then -t / 2 * ((c3 j l l + c3 l j j) / sqrt n) else 0)| ≤
        (if j ∈ Reg ∧ l ∈ Reg then (covXW j l t 1 Tm n).eval c3 R x else 0) := by
      by_cases h : j ∈ Reg ∧ l ∈ Reg
      · rw [if_pos h, if_pos h]
        have hj := hreg j h.1 l h.2
        have hl := hreg l h.2 j h.1
        have := covKX_avgW ν x t Reg j l h hn c3 R hTm hj.1 hl.1 hj.2.1 hl.2.1 hj.2.2.1 hl.2.2.1
          hj.2.2.2 hl.2.2.2
        rw [hm3] at this
        simpa using this
      · rw [if_neg h, if_neg h]; unfold Section811.covKX; rw [if_neg h]; simp
    have e2 : 2 * (if j ∈ Reg ∧ l ∈ Reg then (covXW j l t 1 Tm n).smul (|H j l| / 2)
        else AvgW.zero).eval c3 R x =
        |H j l| * (if j ∈ Reg ∧ l ∈ Reg then (covXW j l t 1 Tm n).eval c3 R x else 0) := by
      split_ifs
      · rw [AvgW.eval_smul]; ring
      · rw [AvgW.eval_zero]; ring
    rw [e2]
    have e : H j l * (Section811.rho0 x j l - R j l + 1 * Section811.covKX ν x t Reg j l +
        ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * Section811.covKY ν x t Reg j l) -
        H j l * (if j ∈ Reg ∧ l ∈ Reg then -t / 2 * ((c3 j l l + c3 l j j) / sqrt n) else 0) -
        H j l * linRho x R j l =
        H j l * (Section811.rho0 x j l - R j l - linRho x R j l) +
        H j l * (Section811.covKX ν x t Reg j l -
          (if j ∈ Reg ∧ l ∈ Reg then -t / 2 * ((c3 j l l + c3 l j j) / sqrt n) else 0)) +
        H j l * (((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * Section811.covKY ν x t Reg j l) := by ring
    rw [e]
    have hH := abs_nonneg (H j l)
    refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by unfold linRho quadRho; exact hr) hH
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX hH
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (abs_nonneg _)) hH
  rw [← sub_div, ← sub_div]
  simp only [← Finset.sum_sub_distrib]
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l _ => key j l)).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Section813
end OrdinaryWildThreeHalves
