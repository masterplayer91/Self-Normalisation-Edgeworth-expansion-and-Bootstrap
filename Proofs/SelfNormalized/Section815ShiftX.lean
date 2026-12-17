/-
  The cubic (X) part of the inner shift in terms of normalized cubic column sums.
-/
import SelfNormalized.Section815LipAvg

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n p : ℕ}

theorem colA_sq_eq (x : Rows n p) (j : Fin p) (i : Fin n) :
    Section811.colA x j i ^ 2 = Section811.dev x i j ^ 2 / ∑ k, Section811.dev x k j ^ 2 := by
  unfold Section811.colA
  rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem cW_eq_colA (x : Rows n p) (i : Fin n) (j l : Fin p) :
    Section811.cW x i j l = Section811.colA x j i * Section811.colA x l i := by
  unfold Section811.cW Section811.colA Section811.Q0
  have h : ∀ j, ∑ i, Section811.dev x i j * Section811.dev x i j = ∑ i, Section811.dev x i j ^ 2 :=
    fun j => by simp [_root_.sq]
  rw [h, h, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_mul_div_comm]

/-- The β-weighted column sums are the normalized cubic sums. -/
theorem w3Beta_colA (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) (m : Fin p) :
    ∑ i, Section811.w3Beta x H i * Section811.colA x m i = AvgW.betaSam univ H x m := by
  unfold Section811.w3Beta AvgW.betaSam AvgW.T3
  simp only [cW_eq_colA]
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  set ca := Section811.colA x a
  set cb := Section811.colA x b
  set cm := Section811.colA x m
  set r := Section811.rho0 x a b
  have e : (∑ i, ca i * cb i * cm i) - r * (∑ i, ca i * ca i * cm i + ∑ i, cb i * cb i * cm i) / 2 =
      ∑ i, (ca i * cb i * cm i - r * (ca i * ca i * cm i + cb i * cb i * cm i) / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The lift part of `movedX` as normalized cubic sums. -/
theorem movedX_eq (x : Rows n p) (t : ℝ) (β : Vec n) (j l : Fin p) :
    Section811.movedX x t β j l = -t / 2 *
      (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
        ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2) +
      ∑ i, β i * (Section811.colA x j i + Section811.colA x l i) := by
  unfold Section811.movedX
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : Section811.liftR x id t j i = -t / 2 * Section811.colA x j i ^ 2 := by
    rw [colA_sq_eq]; unfold Section811.liftR; simp only [id]; field_simp
  have hl : Section811.liftR x id t l i = -t / 2 * Section811.colA x l i ^ 2 := by
    rw [colA_sq_eq]; unfold Section811.liftR; simp only [id]; field_simp
  have aj : Section811.liftA x id j i = Section811.colA x j i := rfl
  have al : Section811.liftA x id l i = Section811.colA x l i := rfl
  rw [hj, hl, aj, al]; ring

/-- **The X part of the shift on regular pairs** (skewness one). -/
theorem movedX_sub_covKX (ν : ProbabilityMeasure ℝ) (hm3 : (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1)
    (x : Rows n p) (t : ℝ) (β : Vec n) (Reg : Finset (Fin p)) (j l : Fin p) :
    Section811.movedX x t β j l - Section811.covKX ν x t Reg j l =
      (if j ∈ Reg ∧ l ∈ Reg then 0 else -t / 2 *
        (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
          ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2)) +
      ∑ i, β i * (Section811.colA x j i + Section811.colA x l i) := by
  rw [movedX_eq]
  by_cases h : j ∈ Reg ∧ l ∈ Reg
  · rw [covKX_eq ν x t Reg j l h, hm3, if_pos h]; ring
  · unfold Section811.covKX; rw [if_neg h, if_neg h]; ring

/-- The β-weighted pair sum at the linearized multipliers. -/
theorem linBeta_pair (x : Rows n (p + 1)) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (g : ℝ)
    (j l : Fin (p + 1)) :
    ∑ i, Section811.linBeta x H g i * (Section811.colA x j i + Section811.colA x l i) =
      (AvgW.betaSam univ H x j + AvgW.betaSam univ H x l) / g := by
  rw [← w3Beta_colA, ← w3Beta_colA, ← Finset.sum_add_distrib, Finset.sum_div]
  unfold Section811.linBeta
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The cubic part of the shift. -/
def shiftX (x : Rows n (p + 1)) (t g : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Reg : Finset (Fin (p + 1))) : ℝ :=
  (∑ j, ∑ l, H j l * ((if j ∈ Reg ∧ l ∈ Reg then 0 else -t / 2 *
        (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
          ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2)) +
      (AvgW.betaSam univ H x j + AvgW.betaSam univ H x l) / g)) / 2

theorem shiftX_eq (ν : ProbabilityMeasure ℝ) (hm3 : (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1)
    (x : Rows n (p + 1)) (t g : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Reg : Finset (Fin (p + 1))) :
    (∑ j, ∑ l, H j l * ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      (Section811.movedX x t (Section811.linBeta x H g) j l - Section811.covKX ν x t Reg j l))) / 2 =
      shiftX x t g H Reg := by
  unfold shiftX
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hm3, one_mul, movedX_sub_covKX ν hm3, linBeta_pair]

theorem colA_sq_sum_le (x : Rows n p) (j : Fin p) : ∑ i, Section811.colA x j i ^ 2 ≤ 1 := by
  simp only [colA_sq_eq, ← Finset.sum_div]
  exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem colA_abs_le_one (x : Rows n p) (j : Fin p) (i : Fin n) : |Section811.colA x j i| ≤ 1 := by
  have h := (Finset.single_le_sum (fun k _ => sq_nonneg (Section811.colA x j k)) (Finset.mem_univ i)).trans
    (colA_sq_sum_le x j)
  rw [← sq_abs] at h
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [abs_nonneg (Section811.colA x j i)]) |>.trans' (le_of_eq (abs_abs _).symm)

theorem colA_cube_abs_le (x : Rows n p) (j l : Fin p) :
    |∑ i, Section811.colA x j i * Section811.colA x l i ^ 2| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (colA_sq_sum_le x l))
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Section811.colA x l i))]
  exact mul_le_of_le_one_left (sq_nonneg _) (colA_abs_le_one x j i)

/-- Population centre of the cubic shift part. -/
def shiftXpop (c3 : Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → ℝ) (R : Fin (p + 1) → Fin (p + 1) → ℝ)
    (g : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (n : ℕ) : ℝ :=
  (∑ j, ∑ l, H j l * ((AvgW.betaPop univ H R c3 n j + AvgW.betaPop univ H R c3 n l) / g)) / 2

/-- Its weights. -/
def shiftXW (R : Fin (p + 1) → Fin (p + 1) → ℝ) (g Tm T3m : ℝ) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (n : ℕ) : AvgW (p + 1) :=
  AvgW.fsum (univ ×ˢ univ) fun jl => ((AvgW.betaW univ H R Tm T3m n jl.1).add
    (AvgW.betaW univ H R Tm T3m n jl.2)).smul (|H jl.1 jl.2| / (2 * |g|))

theorem shiftXW_nonneg (R : Fin (p + 1) → Fin (p + 1) → ℝ) (g : ℝ) {Tm T3m : ℝ} (hTm : 0 ≤ Tm)
    (hT3 : 0 ≤ T3m) (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (n : ℕ) :
    (shiftXW R g Tm T3m H n).Nonneg :=
  AvgW.fsum_nonneg _ fun _ _ => AvgW.smul_nonneg' (AvgW.add_nonneg' (AvgW.betaW_nonneg _ _ _ hTm hT3 _ _)
    (AvgW.betaW_nonneg _ _ _ hTm hT3 _ _)) (by positivity)

/-- **Fluctuation of the cubic shift part.** Irregular pairs are charged crudely. -/
theorem shiftX_fluct {n : ℕ} (hn : 0 < n) (x : Rows n (p + 1)) (t g : ℝ) (hg : g ≠ 0)
    (H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (Reg : Finset (Fin (p + 1)))
    (R : Fin (p + 1) → Fin (p + 1) → ℝ) (c3 : Fin (p + 1) → Fin (p + 1) → Fin (p + 1) → ℝ)
    {Tm T3m : ℝ} (hTm : 0 ≤ Tm) (hT3m : 0 ≤ T3m)
    (htri : ∀ a b c : Fin (p + 1), |AvgW.T3 x a b c - c3 a b c / sqrt n| ≤
      (AvgW.triW a b c Tm n).eval c3 R x)
    (hrho : ∀ a b, |Section811.rho0 x a b - R a b| ≤ (AvgW.rhoW a b (R a b)).eval c3 R x)
    (hT3 : ∀ a b m, |AvgW.T3 x a a m| + |AvgW.T3 x b b m| ≤ T3m) :
    |shiftX x t g H Reg - shiftXpop c3 R g H n| ≤
      (∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then 0 else |H j l| * |t| / 2) +
        (shiftXW R g Tm T3m H n).eval c3 R x := by
  classical
  have hb : ∀ m, |AvgW.betaSam univ H x m - AvgW.betaPop univ H R c3 n m| ≤
      (AvgW.betaW univ H R Tm T3m n m).eval c3 R x := fun m =>
    AvgW.betaSam_avgW hn x univ m H R c3 hTm hT3m (fun a b c _ _ => htri a b c)
      (fun a _ b _ => hrho a b) (fun a _ b _ => hT3 a b m)
  have hga : 0 < |g| := abs_pos.mpr hg
  unfold shiftX shiftXpop shiftXW
  rw [AvgW.eval_fsum, Finset.sum_product, ← sub_div]
  simp only [← Finset.sum_sub_distrib]
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  have key : ∀ j l, |H j l * ((if j ∈ Reg ∧ l ∈ Reg then 0 else -t / 2 *
        (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
          ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2)) +
      (AvgW.betaSam univ H x j + AvgW.betaSam univ H x l) / g) -
      H j l * ((AvgW.betaPop univ H R c3 n j + AvgW.betaPop univ H R c3 n l) / g)| ≤
      2 * (if j ∈ Reg ∧ l ∈ Reg then 0 else |H j l| * |t| / 2) +
      2 * ((((AvgW.betaW univ H R Tm T3m n j).add (AvgW.betaW univ H R Tm T3m n l)).smul
        (|H j l| / (2 * |g|))).eval c3 R x) := by
    intro j l
    rw [AvgW.eval_smul, AvgW.eval_add]
    have e : H j l * ((if j ∈ Reg ∧ l ∈ Reg then 0 else -t / 2 *
        (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
          ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2)) +
      (AvgW.betaSam univ H x j + AvgW.betaSam univ H x l) / g) -
      H j l * ((AvgW.betaPop univ H R c3 n j + AvgW.betaPop univ H R c3 n l) / g) =
      H j l * (if j ∈ Reg ∧ l ∈ Reg then 0 else -t / 2 *
        (∑ i, Section811.colA x j i * Section811.colA x l i ^ 2 +
          ∑ i, Section811.colA x l i * Section811.colA x j i ^ 2)) +
      H j l / g * ((AvgW.betaSam univ H x j - AvgW.betaPop univ H R c3 n j) +
        (AvgW.betaSam univ H x l - AvgW.betaPop univ H R c3 n l)) := by ring
    rw [e]
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · split_ifs with h
      · simp
      · rw [abs_mul, abs_mul, abs_div, abs_neg, abs_two]
        have := (abs_add _ _).trans (add_le_add (colA_cube_abs_le x j l) (colA_cube_abs_le x l j))
        have hH := abs_nonneg (H j l); have ht := abs_nonneg t
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |H j l| * (|t| / 2))
        linarith
    · rw [abs_mul, abs_div]
      have h1 := (abs_add _ _).trans (add_le_add (hb j) (hb l))
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |H j l| / |g|)
      have e2 : 2 * (|H j l| / (2 * |g|) * ((AvgW.betaW univ H R Tm T3m n j).eval c3 R x +
          (AvgW.betaW univ H R Tm T3m n l).eval c3 R x)) = |H j l| / |g| *
          ((AvgW.betaW univ H R Tm T3m n j).eval c3 R x + (AvgW.betaW univ H R Tm T3m n l).eval c3 R x) := by
        field_simp; ring
      rw [e2]; exact this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l _ => key j l)).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Section813
end OrdinaryWildThreeHalves
