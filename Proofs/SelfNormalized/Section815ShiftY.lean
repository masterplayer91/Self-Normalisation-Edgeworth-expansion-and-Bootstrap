/-
  The quartic (Y) part of the inner shift: a crude bound by positive fourth-degree column sums.
-/
import SelfNormalized.Section815ShiftX

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n p : ℕ}

/-- Positive quartic pair sums `Σ_i a_ij² a_il²`. -/
def P4 (x : Rows n p) (j l : Fin p) : ℝ :=
  ∑ i, Section811.colA x j i ^ 2 * Section811.colA x l i ^ 2

theorem P4_nonneg (x : Rows n p) (j l : Fin p) : 0 ≤ P4 x j l :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem rho0_abs_le_one (x : Rows n p) (j l : Fin p) : |Section811.rho0 x j l| ≤ 1 := by
  rw [← Section811.liftA_prod_rho0]
  have hj := colA_sq_sum_le x j
  have hl := colA_sq_sum_le x l
  have h : ∀ i, |Section811.liftA x id j i * Section811.liftA x id l i| ≤
      (Section811.colA x j i ^ 2 + Section811.colA x l i ^ 2) / 2 := fun i => by
    show |Section811.colA x j i * Section811.colA x l i| ≤ _
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Section811.colA x j i + Section811.colA x l i),
      sq_nonneg (Section811.colA x j i - Section811.colA x l i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith

theorem movedY_eq (x : Rows n p) (t : ℝ) (β : Vec n) (j l : Fin p) :
    Section811.movedY x t β j l = t ^ 2 / 4 * P4 x j l -
      t / 2 * ∑ i, β i * (Section811.colA x j i ^ 2 + Section811.colA x l i ^ 2) + ∑ i, β i ^ 2 := by
  unfold Section811.movedY P4
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : Section811.liftR x id t j i = -t / 2 * Section811.colA x j i ^ 2 := by
    rw [colA_sq_eq]; unfold Section811.liftR; simp only [id]; field_simp
  have hl : Section811.liftR x id t l i = -t / 2 * Section811.colA x l i ^ 2 := by
    rw [colA_sq_eq]; unfold Section811.liftR; simp only [id]; field_simp
  rw [hj, hl]; ring

theorem covKY_eq (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (Reg : Finset (Fin p))
    (j l : Fin p) (h : j ∈ Reg ∧ l ∈ Reg) :
    Section811.covKY ν x t Reg j l = t ^ 2 / 4 * (∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l := by
  unfold Section811.covKY P4
  rw [if_pos h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Section811.YrefRow
  have e : (fun y : ℝ => t ^ 2 / 4 * ((y * Section811.colA x j i) ^ 2 * (y * Section811.colA x l i) ^ 2)) =
      fun y => (t ^ 2 / 4 * (Section811.colA x j i ^ 2 * Section811.colA x l i ^ 2)) * y ^ 4 := by
    funext y; ring
  rw [e, integral_const_mul]; ring

/-- Column loads of `|H|`. -/
def hLoad (H : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : ℝ := ∑ l, (|H j l| + |H l j|) / 2

theorem hLoad_nonneg (H : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) : 0 ≤ hLoad H j :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w3Beta_abs_le (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) (i : Fin n) :
    |Section811.w3Beta x H i| ≤ ∑ j, hLoad H j * Section811.colA x j i ^ 2 := by
  unfold Section811.w3Beta hLoad
  simp only [cW_eq_colA]
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  have hterm : ∀ j l, |H j l * (Section811.colA x j i * Section811.colA x l i -
      Section811.rho0 x j l * (Section811.colA x j i * Section811.colA x j i +
        Section811.colA x l i * Section811.colA x l i) / 2)| ≤
      |H j l| * (Section811.colA x j i ^ 2 + Section811.colA x l i ^ 2) := fun j l => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hr := rho0_abs_le_one x j l
    set a := Section811.colA x j i; set b := Section811.colA x l i
    set r := Section811.rho0 x j l
    have h1 : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
    have h2 : |r * (a * a + b * b) / 2| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg (by nlinarith [sq_nonneg a, sq_nonneg b] : 0 ≤ a * a + b * b)]
      have := mul_le_mul_of_nonneg_right hr (by nlinarith [sq_nonneg a, sq_nonneg b] : 0 ≤ a * a + b * b)
      nlinarith
    have := abs_sub (a * b) (r * (a * a + b * b) / 2)
    linarith
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ =>
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => hterm j l)) (le_of_eq ?_))
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j l => |H j l| * Section811.colA x l i ^ 2)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

theorem w3Beta_sq_le (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i, Section811.w3Beta x H i ^ 2 ≤ ∑ j, ∑ l, hLoad H j * hLoad H l * P4 x j l := by
  have h : ∀ i, Section811.w3Beta x H i ^ 2 ≤ (∑ j, hLoad H j * Section811.colA x j i ^ 2) ^ 2 :=
    fun i => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (w3Beta_abs_le x H i) 2
  have e : ∀ i, (∑ j, hLoad H j * Section811.colA x j i ^ 2) ^ 2 =
      ∑ j, ∑ l, hLoad H j * hLoad H l * (Section811.colA x j i ^ 2 * Section811.colA x l i ^ 2) := by
    intro i
    rw [_root_.sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp only [e]
  unfold P4
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- **Crude bound for the quartic part, per pair.** -/
theorem movedY_sub_covKY_le (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (β : Vec n)
    (Reg : Finset (Fin p)) (j l : Fin p) (hm4 : 0 ≤ ∫ w, w ^ 4 ∂(ν : Measure ℝ)) :
    |Section811.movedY x t β j l - Section811.covKY ν x t Reg j l| ≤
      t ^ 2 / 4 * (1 + ∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l +
        t ^ 2 / 8 * (P4 x j j + P4 x l l) + 2 * ∑ i, β i ^ 2 := by
  rw [movedY_eq]
  set m4 := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  have hK : |Section811.covKY ν x t Reg j l| ≤ t ^ 2 / 4 * m4 * P4 x j l := by
    by_cases h : j ∈ Reg ∧ l ∈ Reg
    · rw [covKY_eq ν x t Reg j l h, abs_of_nonneg (by have := P4_nonneg x j l; positivity)]
    · unfold Section811.covKY; rw [if_neg h, abs_zero]; have := P4_nonneg x j l; positivity
  have hmid : |t / 2 * ∑ i, β i * (Section811.colA x j i ^ 2 + Section811.colA x l i ^ 2)| ≤
      ∑ i, β i ^ 2 + t ^ 2 / 8 * (P4 x j j + P4 x l l) := by
    unfold P4
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e : ∑ i, β i ^ 2 + t ^ 2 / 8 * (∑ i, Section811.colA x j i ^ 2 * Section811.colA x j i ^ 2 +
        ∑ i, Section811.colA x l i ^ 2 * Section811.colA x l i ^ 2) =
        ∑ i, (β i ^ 2 + t ^ 2 / 8 * (Section811.colA x j i ^ 2 * Section811.colA x j i ^ 2 +
          Section811.colA x l i ^ 2 * Section811.colA x l i ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    set a := Section811.colA x j i ^ 2; set b := Section811.colA x l i ^ 2
    have ha : Section811.colA x j i ^ 2 * Section811.colA x j i ^ 2 = a ^ 2 := by rw [_root_.sq a]
    have hb : Section811.colA x l i ^ 2 * Section811.colA x l i ^ 2 = b ^ 2 := by rw [_root_.sq b]
    rw [ha, hb, abs_le]
    constructor <;> nlinarith [sq_nonneg (β i + t / 4 * (a + b)), sq_nonneg (β i - t / 4 * (a + b)),
      sq_nonneg (a - b)]
  have hP := P4_nonneg x j l
  have hb0 : 0 ≤ ∑ i, β i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have t1 := abs_sub (t ^ 2 / 4 * P4 x j l - t / 2 * ∑ i, β i * (Section811.colA x j i ^ 2 +
    Section811.colA x l i ^ 2) + ∑ i, β i ^ 2) (Section811.covKY ν x t Reg j l)
  have t2 := abs_add (t ^ 2 / 4 * P4 x j l - t / 2 * ∑ i, β i * (Section811.colA x j i ^ 2 +
    Section811.colA x l i ^ 2)) (∑ i, β i ^ 2)
  have t3 := abs_sub (t ^ 2 / 4 * P4 x j l) (t / 2 * ∑ i, β i * (Section811.colA x j i ^ 2 +
    Section811.colA x l i ^ 2))
  rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 4 * P4 x j l)] at t3
  rw [abs_of_nonneg hb0] at t2
  have : t ^ 2 / 4 * (1 + m4) * P4 x j l = t ^ 2 / 4 * P4 x j l + t ^ 2 / 4 * m4 * P4 x j l := by ring
  linarith

/-- Crude width of the quartic shift part. -/
def shiftYW (m4 t g : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) : ℝ :=
  |m4 - 1| / 2 * ∑ j, ∑ l, |H j l| * (t ^ 2 / 4 * (1 + m4) * P4 x j l +
    t ^ 2 / 8 * (P4 x j j + P4 x l l) + 2 * ((∑ a, ∑ b, hLoad H a * hLoad H b * P4 x a b) / g ^ 2))

theorem linBeta_sq_le (x : Rows n (p + 1)) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (g : ℝ) :
    ∑ i, Section811.linBeta x H g i ^ 2 ≤
      (∑ a, ∑ b, hLoad H a * hLoad H b * P4 x a b) / g ^ 2 := by
  unfold Section811.linBeta
  simp only [div_pow, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (w3Beta_sq_le x H) (sq_nonneg g)

/-- **The quartic shift part is crude-small.** -/
theorem shiftY_le (ν : ProbabilityMeasure ℝ) (x : Rows n (p + 1)) (t g : ℝ)
    (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (Reg : Finset (Fin (p + 1)))
    (hm4 : 0 ≤ ∫ w, w ^ 4 ∂(ν : Measure ℝ)) :
    |(∑ j, ∑ l, H j l * (((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
      (Section811.movedY x t (Section811.linBeta x H g) j l - Section811.covKY ν x t Reg j l))) / 2| ≤
      shiftYW (∫ w, w ^ 4 ∂(ν : Measure ℝ)) t g H x := by
  unfold shiftYW
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  have key : ∀ j l, |H j l * (((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
      (Section811.movedY x t (Section811.linBeta x H g) j l - Section811.covKY ν x t Reg j l))| ≤
      |∫ w, w ^ 4 ∂(ν : Measure ℝ) - 1| * (|H j l| *
      (t ^ 2 / 4 * (1 + ∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l + t ^ 2 / 8 * (P4 x j j + P4 x l l) +
        2 * ((∑ a, ∑ b, hLoad H a * hLoad H b * P4 x a b) / g ^ 2))) := by
    intro j l
    rw [abs_mul, abs_mul]
    have h := (movedY_sub_covKY_le ν x t (Section811.linBeta x H g) Reg j l hm4).trans
      (by have := linBeta_sq_le x H g; linarith :
        t ^ 2 / 4 * (1 + ∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l + t ^ 2 / 8 * (P4 x j j + P4 x l l) +
          2 * ∑ i, Section811.linBeta x H g i ^ 2 ≤
        t ^ 2 / 4 * (1 + ∫ w, w ^ 4 ∂(ν : Measure ℝ)) * P4 x j l + t ^ 2 / 8 * (P4 x j j + P4 x l l) +
          2 * ((∑ a, ∑ b, hLoad H a * hLoad H b * P4 x a b) / g ^ 2))
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg (H j l)))
      (abs_nonneg (∫ w, w ^ 4 ∂(ν : Measure ℝ) - 1))
    calc _ = |∫ w, w ^ 4 ∂(ν : Measure ℝ) - 1| * (|H j l| * |Section811.movedY x t
          (Section811.linBeta x H g) j l - Section811.covKY ν x t Reg j l|) := by ring
      _ ≤ _ := this
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => key j l))).trans (le_of_eq ?_)
  simp only [← Finset.mul_sum]; ring

end Section813
end OrdinaryWildThreeHalves
