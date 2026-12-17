/-
  A uniform format for x-level fluctuation bounds: Lipschitz in the centred averages of the
  monomials y_j y_l y_m, y_j y_l, y_j², y_j, and its half-sample split.
-/
import SelfNormalized.Section815CentreFluct

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {p : ℕ}

/-- Weights of a Lipschitz-in-averages bound. -/
structure AvgW (p : ℕ) where
  w3 : Fin p → Fin p → Fin p → ℝ
  w2 : Fin p → Fin p → ℝ
  wq : Fin p → ℝ
  w1 : Fin p → ℝ

namespace AvgW

def zero : AvgW p := ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

def add (A B : AvgW p) : AvgW p :=
  ⟨fun j l m => A.w3 j l m + B.w3 j l m, fun j l => A.w2 j l + B.w2 j l,
    fun j => A.wq j + B.wq j, fun j => A.w1 j + B.w1 j⟩

def smul (c : ℝ) (A : AvgW p) : AvgW p :=
  ⟨fun j l m => c * A.w3 j l m, fun j l => c * A.w2 j l, fun j => c * A.wq j, fun j => c * A.w1 j⟩

def Nonneg (A : AvgW p) : Prop :=
  (∀ j l m, 0 ≤ A.w3 j l m) ∧ (∀ j l, 0 ≤ A.w2 j l) ∧ (∀ j, 0 ≤ A.wq j) ∧ (∀ j, 0 ≤ A.w1 j)

/-- The weighted absolute deviation of the averages of `x` (`N` rows). -/
def eval {N : ℕ} (A : AvgW p) (c3 : Fin p → Fin p → Fin p → ℝ) (R : Fin p → Fin p → ℝ)
    (x : Rows N p) : ℝ :=
  (∑ j, ∑ l, ∑ m, A.w3 j l m * |(∑ i, x i j * x i l * x i m) / N - c3 j l m|) +
    (∑ j, ∑ l, A.w2 j l * |(∑ i, x i j * x i l) / N - R j l|) +
    (∑ j, A.wq j * |(∑ i, x i j ^ 2) / N - 1|) + (∑ j, A.w1 j * |(∑ i, x i j) / N|)

theorem eval_add {N : ℕ} (A B : AvgW p) (c3 R) (x : Rows N p) :
    (A.add B).eval c3 R x = A.eval c3 R x + B.eval c3 R x := by
  unfold eval add
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem eval_smul {N : ℕ} (c : ℝ) (A : AvgW p) (c3 R) (x : Rows N p) :
    (A.smul c).eval c3 R x = c * A.eval c3 R x := by
  unfold eval smul
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem eval_nonneg {N : ℕ} {A : AvgW p} (hA : A.Nonneg) (c3 R) (x : Rows N p) :
    0 ≤ A.eval c3 R x := by
  obtain ⟨h3, h2, hq, h1⟩ := hA
  unfold eval
  have a := Finset.sum_nonneg fun j (_ : j ∈ univ) => Finset.sum_nonneg fun l (_ : l ∈ univ) =>
    Finset.sum_nonneg fun m (_ : m ∈ univ) => mul_nonneg (h3 j l m)
      (abs_nonneg ((∑ i, x i j * x i l * x i m) / N - c3 j l m))
  have b := Finset.sum_nonneg fun j (_ : j ∈ univ) => Finset.sum_nonneg fun l (_ : l ∈ univ) =>
    mul_nonneg (h2 j l) (abs_nonneg ((∑ i, x i j * x i l) / N - R j l))
  have c := Finset.sum_nonneg fun j (_ : j ∈ univ) =>
    mul_nonneg (hq j) (abs_nonneg ((∑ i, x i j ^ 2) / N - 1))
  have d := Finset.sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (h1 j) (abs_nonneg ((∑ i, x i j) / N))
  linarith

/-- The half width: the same weights on a half, normalized by the full `N`. -/
def half {m N : ℕ} (A : AvgW p) (c3 : Fin p → Fin p → Fin p → ℝ) (R : Fin p → Fin p → ℝ)
    (a : Rows m p) : ℝ :=
  (∑ j, ∑ l, ∑ k, A.w3 j l k * |cSum (fun y => y j * y l * y k) (c3 j l k) a / N|) +
    (∑ j, ∑ l, A.w2 j l * |cSum (fun y => y j * y l) (R j l) a / N|) +
    (∑ j, A.wq j * |cSum (fun y => y j ^ 2) 1 a / N|) + (∑ j, A.w1 j * |cSum (fun y => y j) 0 a / N|)

theorem cSum_avg {N : ℕ} (hN : 0 < N) (f : Vec p → ℝ) (μ : ℝ) (x : Rows N p) :
    cSum f μ x / N = (∑ i, f (x i)) / N - μ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold cSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

set_option maxHeartbeats 2000000 in
/-- **Half split of a Lipschitz-in-averages bound.** -/
theorem eval_le_halves {k l : ℕ} (hN : 0 < k + l) {A : AvgW p} (hA : A.Nonneg) (c3 R)
    (x : Rows (k + l) p) :
    A.eval c3 R x ≤ A.half (N := k + l) c3 R (WildTangentStrip.halves k l x).1 +
      A.half (N := k + l) c3 R (WildTangentStrip.halves k l x).2 := by
  obtain ⟨h3, h2, hq, h1⟩ := hA
  have key : ∀ (f : Vec p → ℝ) (μ w : ℝ), 0 ≤ w →
      w * |(∑ i, f (x i)) / ((k + l : ℕ) : ℝ) - μ| ≤
        w * |cSum f μ (WildTangentStrip.halves k l x).1 / ((k + l : ℕ) : ℝ)| +
        w * |cSum f μ (WildTangentStrip.halves k l x).2 / ((k + l : ℕ) : ℝ)| := by
    intro f μ w hw
    rw [← cSum_avg hN f μ x, cSum_halves f μ x, add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add _ _) hw
  unfold eval half
  have s3 := Finset.sum_le_sum fun j (_ : j ∈ univ) => Finset.sum_le_sum fun l' (_ : l' ∈ univ) =>
    Finset.sum_le_sum fun m (_ : m ∈ univ) =>
      key (fun y => y j * y l' * y m) (c3 j l' m) (A.w3 j l' m) (h3 j l' m)
  have s2 := Finset.sum_le_sum fun j (_ : j ∈ univ) => Finset.sum_le_sum fun l' (_ : l' ∈ univ) =>
    key (fun y => y j * y l') (R j l') (A.w2 j l') (h2 j l')
  have sq := Finset.sum_le_sum fun j (_ : j ∈ univ) => key (fun y => y j ^ 2) 1 (A.wq j) (hq j)
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ univ) => key (fun y => y j) 0 (A.w1 j) (h1 j)
  simp only [Finset.sum_add_distrib, sub_zero] at s3 s2 sq s1 ⊢
  linarith only [s3, s2, sq, s1]

theorem half_nonneg {m N : ℕ} {A : AvgW p} (hA : A.Nonneg) (c3 R) (a : Rows m p) :
    0 ≤ A.half (N := N) c3 R a := by
  obtain ⟨h3, h2, hq, h1⟩ := hA
  unfold half
  have := Finset.sum_nonneg fun j (_ : j ∈ univ) => Finset.sum_nonneg fun l (_ : l ∈ univ) =>
    Finset.sum_nonneg fun k (_ : k ∈ univ) => mul_nonneg (h3 j l k)
      (abs_nonneg (cSum (fun y => y j * y l * y k) (c3 j l k) a / N))
  have := Finset.sum_nonneg fun j (_ : j ∈ univ) => Finset.sum_nonneg fun l (_ : l ∈ univ) =>
    mul_nonneg (h2 j l) (abs_nonneg (cSum (fun y => y j * y l) (R j l) a / N))
  have := Finset.sum_nonneg fun j (_ : j ∈ univ) =>
    mul_nonneg (hq j) (abs_nonneg (cSum (fun y => y j ^ 2) 1 a / N))
  have := Finset.sum_nonneg fun j (_ : j ∈ univ) =>
    mul_nonneg (h1 j) (abs_nonneg (cSum (fun y => y j) 0 a / N))
  linarith

theorem half_measurable {m N : ℕ} (A : AvgW p) (c3 R) :
    Measurable (A.half (m := m) (N := N) c3 R) := by
  have g : ∀ (f : Vec p → ℝ) (μ w : ℝ), Measurable f →
      Measurable fun a : Rows m p => w * |cSum f μ a / N| := fun f μ w hf => by
    unfold cSum
    exact measurable_const.mul (((Finset.measurable_sum _ fun i _ =>
      (hf.comp (measurable_pi_apply i)).sub_const _).div_const _).abs)
  unfold half
  refine ((Measurable.add ?_ ?_).add ?_).add ?_
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun l _ =>
      Finset.measurable_sum _ fun k _ => g _ _ _ (by fun_prop)
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun l _ => g _ _ _ (by fun_prop)
  · exact Finset.measurable_sum _ fun j _ => g _ _ _ (by fun_prop)
  · exact Finset.measurable_sum _ fun j _ => g _ _ _ (by fun_prop)

def s3 (j l m : Fin p) (c : ℝ) : AvgW p :=
  ⟨fun a b d => if a = j ∧ b = l ∧ d = m then c else 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
def s2 (j l : Fin p) (c : ℝ) : AvgW p :=
  ⟨fun _ _ _ => 0, fun a b => if a = j ∧ b = l then c else 0, fun _ => 0, fun _ => 0⟩
def sq (j : Fin p) (c : ℝ) : AvgW p :=
  ⟨fun _ _ _ => 0, fun _ _ => 0, fun a => if a = j then c else 0, fun _ => 0⟩
def s1 (j : Fin p) (c : ℝ) : AvgW p :=
  ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ => 0, fun a => if a = j then c else 0⟩

theorem s3_nonneg (j l m : Fin p) {c : ℝ} (hc : 0 ≤ c) : (s3 j l m c).Nonneg :=
  ⟨fun _ _ _ => by unfold s3; dsimp only; split_ifs <;> simp [hc], fun _ _ => le_rfl,
    fun _ => le_rfl, fun _ => le_rfl⟩
theorem s2_nonneg (j l : Fin p) {c : ℝ} (hc : 0 ≤ c) : (s2 j l c).Nonneg :=
  ⟨fun _ _ _ => le_rfl, fun _ _ => by unfold s2; dsimp only; split_ifs <;> simp [hc],
    fun _ => le_rfl, fun _ => le_rfl⟩
theorem sq_nonneg' (j : Fin p) {c : ℝ} (hc : 0 ≤ c) : (sq j c).Nonneg :=
  ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ => by unfold sq; dsimp only; split_ifs <;> simp [hc],
    fun _ => le_rfl⟩
theorem s1_nonneg (j : Fin p) {c : ℝ} (hc : 0 ≤ c) : (s1 j c).Nonneg :=
  ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl,
    fun _ => by unfold s1; dsimp only; split_ifs <;> simp [hc]⟩

theorem add_nonneg' {A B : AvgW p} (hA : A.Nonneg) (hB : B.Nonneg) : (A.add B).Nonneg :=
  ⟨fun j l m => add_nonneg (hA.1 j l m) (hB.1 j l m), fun j l => add_nonneg (hA.2.1 j l) (hB.2.1 j l),
    fun j => add_nonneg (hA.2.2.1 j) (hB.2.2.1 j), fun j => add_nonneg (hA.2.2.2 j) (hB.2.2.2 j)⟩

theorem smul_nonneg' {A : AvgW p} (hA : A.Nonneg) {c : ℝ} (hc : 0 ≤ c) : (A.smul c).Nonneg :=
  ⟨fun j l m => mul_nonneg hc (hA.1 j l m), fun j l => mul_nonneg hc (hA.2.1 j l),
    fun j => mul_nonneg hc (hA.2.2.1 j), fun j => mul_nonneg hc (hA.2.2.2 j)⟩

theorem eval_s3 {N : ℕ} (j l m : Fin p) (c : ℝ) (c3 R) (x : Rows N p) :
    (s3 j l m c).eval c3 R x = c * |(∑ i, x i j * x i l * x i m) / N - c3 j l m| := by
  unfold eval s3; dsimp only
  simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  rw [Fintype.sum_eq_single j (fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun d _ => if_neg (fun h => ha h.1)),
    Fintype.sum_eq_single l (fun b hb => Finset.sum_eq_zero fun d _ => if_neg (fun h => hb h.2.1)),
    Fintype.sum_eq_single m (fun d hd => if_neg (fun h => hd h.2.2)), if_pos ⟨rfl, rfl, rfl⟩]

theorem eval_s2 {N : ℕ} (j l : Fin p) (c : ℝ) (c3 R) (x : Rows N p) :
    (s2 j l c).eval c3 R x = c * |(∑ i, x i j * x i l) / N - R j l| := by
  unfold eval s2; dsimp only
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul]
  rw [Fintype.sum_eq_single j (fun a ha => Finset.sum_eq_zero fun b _ => if_neg (fun h => ha h.1)),
    Fintype.sum_eq_single l (fun b hb => if_neg (fun h => hb h.2)), if_pos ⟨rfl, rfl⟩]

theorem eval_sq {N : ℕ} (j : Fin p) (c : ℝ) (c3 R) (x : Rows N p) :
    (sq j c).eval c3 R x = c * |(∑ i, x i j ^ 2) / N - 1| := by
  unfold eval sq; dsimp only
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul]
  simp [Finset.sum_ite_eq']

theorem eval_s1 {N : ℕ} (j : Fin p) (c : ℝ) (c3 R) (x : Rows N p) :
    (s1 j c).eval c3 R x = c * |(∑ i, x i j) / N| := by
  unfold eval s1; dsimp only
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul]
  simp [Finset.sum_ite_eq']

/-- Weights of `colA_tri_fluct`. -/
def triW (j l m : Fin p) (Tm : ℝ) (n : ℕ) : AvgW p :=
  ((((((((s3 j l m 1).add (s1 j 3)).add (s1 l 3)).add (s1 m 3)).add
    (sq j (3 * Tm))).add (s1 j (3 * Tm))).add ((sq l (3 * Tm)).add (s1 l (3 * Tm)))).add
    ((sq m (3 * Tm)).add (s1 m (3 * Tm)))).smul (1 / sqrt n)

theorem triW_nonneg (j l m : Fin p) {Tm : ℝ} (hTm : 0 ≤ Tm) (n : ℕ) : (triW j l m Tm n).Nonneg := by
  have h3 : (0:ℝ) ≤ 3 * Tm := by positivity
  unfold triW
  refine smul_nonneg' ?_ (by positivity)
  refine add_nonneg' (add_nonneg' (add_nonneg' (add_nonneg' (add_nonneg' (add_nonneg'
    (add_nonneg' (s3_nonneg _ _ _ zero_le_one) (s1_nonneg _ (by norm_num))) (s1_nonneg _ (by norm_num)))
    (s1_nonneg _ (by norm_num))) (sq_nonneg' _ h3)) (s1_nonneg _ h3))
    (add_nonneg' (sq_nonneg' _ h3) (s1_nonneg _ h3))) (add_nonneg' (sq_nonneg' _ h3) (s1_nonneg _ h3))

/-- **`colA_tri_fluct` in the `AvgW` format.** -/
theorem colA_tri_avgW {n : ℕ} (hn : 0 < n) (x : Rows n p) (j l m : Fin p) {Tm : ℝ}
    (c3 : Fin p → Fin p → Fin p → ℝ) (R : Fin p → Fin p → ℝ) (hTm : 0 ≤ Tm)
    (hmj : |(∑ i, x i j) / n| ≤ 1 / 8) (hml : |(∑ i, x i l) / n| ≤ 1 / 8)
    (hmm : |(∑ i, x i m) / n| ≤ 1 / 8)
    (hPj : |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 4) (hPl : |(∑ i, x i l ^ 2) / n - 1| ≤ 1 / 4)
    (hPm : |(∑ i, x i m ^ 2) / n - 1| ≤ 1 / 4)
    (hAlm : |(∑ i, x i l * x i m) / n| ≤ 2) (hAjm : |(∑ i, x i j * x i m) / n| ≤ 2)
    (hAjl : |(∑ i, x i j * x i l) / n| ≤ 2)
    (hT : |(∑ i, Section811.dev x i j * Section811.dev x i l * Section811.dev x i m) / n| ≤ Tm) :
    |∑ i, Section811.colA x j i * Section811.colA x l i * Section811.colA x m i -
        c3 j l m / sqrt n| ≤ (triW j l m Tm n).eval c3 R x := by
  have hsn : 0 < sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h := colA_tri_fluct hn x j l m (c := c3 j l m) hTm hmj hml hmm hPj hPl hPm hAlm hAjm hAjl hT
  unfold triW
  rw [eval_smul]
  simp only [eval_add, eval_s3, eval_s1, eval_sq]
  rw [one_div_mul_eq_div, le_div_iff₀ hsn, mul_comm]
  refine h.trans (le_of_eq ?_)
  ring

/-- Weights for the fluctuation of the parent correlation. -/
def rhoW (j l : Fin p) (r : ℝ) : AvgW p :=
  ((((s2 j l 9).add (sq j (|r| / 2 + 8))).add (sq l (|r| / 2 + 8))).add (s1 j 50)).add (s1 l 50)

theorem rhoW_nonneg (j l : Fin p) (r : ℝ) : (rhoW j l r).Nonneg := by
  have h : (0:ℝ) ≤ |r| / 2 + 8 := by positivity
  exact add_nonneg' (add_nonneg' (add_nonneg' (add_nonneg' (s2_nonneg _ _ (by norm_num))
    (sq_nonneg' _ h)) (sq_nonneg' _ h)) (s1_nonneg _ (by norm_num))) (s1_nonneg _ (by norm_num))

theorem sq_le_of_abs {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b * |a| := by
  rw [← sq_abs, _root_.sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg a)

/-- **Fluctuation of the parent correlation in the `AvgW` format.** -/
theorem rho0_avgW {n : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p)
    (c3 : Fin p → Fin p → Fin p → ℝ) (R : Fin p → Fin p → ℝ) (hR : |R j l| ≤ 1)
    (hmj : |(∑ i, x i j) / n| ≤ 1 / 8) (hml : |(∑ i, x i l) / n| ≤ 1 / 8)
    (hA : |(∑ i, x i j * x i l) / n - R j l| ≤ 1 / 24)
    (hPj : |(∑ i, x i j ^ 2) / n - 1| ≤ 1 / 24) (hPl : |(∑ i, x i l ^ 2) / n - 1| ≤ 1 / 24) :
    |Section811.rho0 x j l - R j l| ≤ (rhoW j l (R j l)).eval c3 R x := by
  set mj := (∑ i, x i j) / n
  set ml := (∑ i, x i l) / n
  set A := (∑ i, x i j * x i l) / n
  set Pj := (∑ i, x i j ^ 2) / n
  set Pl := (∑ i, x i l ^ 2) / n
  have hmm : |mj * ml| ≤ 1 / 64 := by
    rw [abs_mul]; have := mul_le_mul hmj hml (abs_nonneg _) (by norm_num); linarith
  have hmj2 : mj ^ 2 ≤ 1 / 64 := by
    have := sq_le_of_abs hmj; have := mul_le_mul_of_nonneg_left hmj (by norm_num : (0:ℝ) ≤ 1 / 8)
    linarith
  have hml2 : ml ^ 2 ≤ 1 / 64 := by
    have := sq_le_of_abs hml; have := mul_le_mul_of_nonneg_left hml (by norm_num : (0:ℝ) ≤ 1 / 8)
    linarith
  have hu : |Section811.Q0 x j l / n - R j l| ≤ 1 / 12 := by
    rw [Q0_avg hn x j l, show A - mj * ml - R j l = (A - R j l) - mj * ml by ring]
    have := abs_sub (A - R j l) (mj * ml); linarith
  have hp : |Section811.Q0 x j j / n - 1| ≤ 1 / 12 := by
    have e := Q0_avg hn x j j
    have ee : ∀ i, x i j * x i j = x i j ^ 2 := fun i => by ring
    simp only [ee] at e
    rw [e, show Pj - mj * mj - 1 = (Pj - 1) - mj ^ 2 by ring]
    have := abs_sub (Pj - 1) (mj ^ 2); rw [abs_of_nonneg (sq_nonneg mj)] at this; linarith
  have hq : |Section811.Q0 x l l / n - 1| ≤ 1 / 12 := by
    have e := Q0_avg hn x l l
    have ee : ∀ i, x i l * x i l = x i l ^ 2 := fun i => by ring
    simp only [ee] at e
    rw [e, show Pl - ml * ml - 1 = (Pl - 1) - ml ^ 2 by ring]
    have := abs_sub (Pl - 1) (ml ^ 2); rw [abs_of_nonneg (sq_nonneg ml)] at this; linarith
  have h := rho0_lin hn x j l hR (hmj.trans (by norm_num)) (hml.trans (by norm_num)) hu hp hq
  have lin : |(A - R j l) - R j l * ((Pj - 1) + (Pl - 1)) / 2| ≤
      |A - R j l| + |R j l| / 2 * (|Pj - 1| + |Pl - 1|) := by
    have t := abs_sub (A - R j l) (R j l * ((Pj - 1) + (Pl - 1)) / 2)
    have t2 : |R j l * ((Pj - 1) + (Pl - 1)) / 2| ≤ |R j l| / 2 * (|Pj - 1| + |Pl - 1|) := by
      rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (abs_add (Pj - 1) (Pl - 1)) (abs_nonneg (R j l))
      linarith
    linarith
  have q1 := sq_le_of_abs hA
  have q2 := sq_le_of_abs hPj
  have q3 := sq_le_of_abs hPl
  have q4 := sq_le_of_abs (hmj.trans (le_refl _))
  have q5 := sq_le_of_abs (hml.trans (le_refl _))
  have tot := abs_add (Section811.rho0 x j l - R j l - ((A - R j l) - R j l * ((Pj - 1) + (Pl - 1)) / 2))
    ((A - R j l) - R j l * ((Pj - 1) + (Pl - 1)) / 2)
  rw [show Section811.rho0 x j l - R j l - ((A - R j l) - R j l * ((Pj - 1) + (Pl - 1)) / 2) +
    ((A - R j l) - R j l * ((Pj - 1) + (Pl - 1)) / 2) = Section811.rho0 x j l - R j l by ring] at tot
  unfold rhoW
  simp only [eval_add, eval_s2, eval_sq, eval_s1]
  have := abs_nonneg (A - R j l); have := abs_nonneg (Pj - 1); have := abs_nonneg (Pl - 1)
  have := abs_nonneg mj; have := abs_nonneg ml; have := abs_nonneg (R j l)
  nlinarith

/-- Finite sums of weights. -/
def fsum {ι : Type*} (S : Finset ι) (f : ι → AvgW p) : AvgW p :=
  ⟨fun j l m => ∑ k ∈ S, (f k).w3 j l m, fun j l => ∑ k ∈ S, (f k).w2 j l,
    fun j => ∑ k ∈ S, (f k).wq j, fun j => ∑ k ∈ S, (f k).w1 j⟩

theorem fsum_nonneg {ι : Type*} (S : Finset ι) {f : ι → AvgW p} (hf : ∀ k ∈ S, (f k).Nonneg) :
    (fsum S f).Nonneg :=
  ⟨fun j l m => Finset.sum_nonneg fun k hk => (hf k hk).1 j l m,
    fun j l => Finset.sum_nonneg fun k hk => (hf k hk).2.1 j l,
    fun j => Finset.sum_nonneg fun k hk => (hf k hk).2.2.1 j,
    fun j => Finset.sum_nonneg fun k hk => (hf k hk).2.2.2 j⟩

theorem eval_zero {N : ℕ} (c3 R) (x : Rows N p) : (zero : AvgW p).eval c3 R x = 0 := by
  unfold eval zero; simp

theorem fsum_empty {ι : Type*} (f : ι → AvgW p) : fsum ∅ f = zero := by
  unfold fsum zero; simp

theorem fsum_insert {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    (f : ι → AvgW p) : fsum (insert a S) f = (f a).add (fsum S f) := by
  unfold fsum add
  simp only [Finset.sum_insert ha]

theorem eval_fsum {ι : Type*} [DecidableEq ι] {N : ℕ} (S : Finset ι) (f : ι → AvgW p) (c3 R)
    (x : Rows N p) : (fsum S f).eval c3 R x = ∑ k ∈ S, (f k).eval c3 R x := by
  induction S using Finset.induction_on with
  | empty => rw [fsum_empty, eval_zero, Finset.sum_empty]
  | @insert a S ha ih => rw [fsum_insert ha, eval_add, ih, Finset.sum_insert ha]

/-- Normalized cubic sum. -/
def T3 {n : ℕ} (x : Rows n p) (a b c : Fin p) : ℝ :=
  ∑ i, Section811.colA x a i * Section811.colA x b i * Section811.colA x c i

/-- The β-weighted column sum at the population, restricted to `K × K`. -/
def betaPop (K : Finset (Fin p)) (H R : Fin p → Fin p → ℝ) (c3 : Fin p → Fin p → Fin p → ℝ)
    (n : ℕ) (m : Fin p) : ℝ :=
  (∑ a ∈ K, ∑ b ∈ K, H a b * (c3 a b m - R a b * (c3 a a m + c3 b b m) / 2)) / 2 / sqrt n

/-- Its sample version. -/
def betaSam {n : ℕ} (K : Finset (Fin p)) (H : Fin p → Fin p → ℝ) (x : Rows n p) (m : Fin p) : ℝ :=
  (∑ a ∈ K, ∑ b ∈ K, H a b * (T3 x a b m - Section811.rho0 x a b * (T3 x a a m + T3 x b b m) / 2)) / 2

/-- Weights of the β-weighted column sum. -/
def betaW (K : Finset (Fin p)) (H R : Fin p → Fin p → ℝ) (Tm T3m : ℝ) (n : ℕ) (m : Fin p) : AvgW p :=
  fsum (K ×ˢ K) fun ab => (((triW ab.1 ab.2 m Tm n).add ((rhoW ab.1 ab.2 (R ab.1 ab.2)).smul (T3m / 2))).add
    (((triW ab.1 ab.1 m Tm n).add (triW ab.2 ab.2 m Tm n)).smul (|R ab.1 ab.2| / 2))).smul (|H ab.1 ab.2| / 2)

theorem betaW_nonneg (K : Finset (Fin p)) (H R : Fin p → Fin p → ℝ) {Tm T3m : ℝ} (hTm : 0 ≤ Tm)
    (hT3 : 0 ≤ T3m) (n : ℕ) (m : Fin p) : (betaW K H R Tm T3m n m).Nonneg :=
  fsum_nonneg _ fun ab _ => smul_nonneg' (add_nonneg' (add_nonneg' (triW_nonneg _ _ _ hTm n)
    (smul_nonneg' (rhoW_nonneg _ _ _) (by positivity))) (smul_nonneg' (add_nonneg'
      (triW_nonneg _ _ _ hTm n) (triW_nonneg _ _ _ hTm n)) (by positivity))) (by positivity)

/-- **Fluctuation of the β-weighted column sum.** -/
theorem betaSam_avgW {n : ℕ} (hn : 0 < n) (x : Rows n p) (K : Finset (Fin p)) (m : Fin p)
    (H R : Fin p → Fin p → ℝ) (c3 : Fin p → Fin p → Fin p → ℝ) {Tm T3m : ℝ} (hTm : 0 ≤ Tm)
    (hT3m : 0 ≤ T3m)
    (htri : ∀ a b c : Fin p, a ∈ K → b ∈ K → |T3 x a b c - c3 a b c / sqrt n| ≤
      (triW a b c Tm n).eval c3 R x)
    (hrho : ∀ a ∈ K, ∀ b ∈ K, |Section811.rho0 x a b - R a b| ≤ (rhoW a b (R a b)).eval c3 R x)
    (hT3 : ∀ a ∈ K, ∀ b ∈ K, |T3 x a a m| + |T3 x b b m| ≤ T3m) :
    |betaSam K H x m - betaPop K H R c3 n m| ≤ (betaW K H R Tm T3m n m).eval c3 R x := by
  classical
  have hsn : 0 < sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have e : betaSam K H x m - betaPop K H R c3 n m =
      ∑ a ∈ K, ∑ b ∈ K, H a b / 2 * ((T3 x a b m - c3 a b m / sqrt n) -
        (Section811.rho0 x a b - R a b) * (T3 x a a m + T3 x b b m) / 2 -
        R a b * ((T3 x a a m - c3 a a m / sqrt n) + (T3 x b b m - c3 b b m / sqrt n)) / 2) := by
    unfold betaSam betaPop
    rw [div_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp; ring
  rw [e]
  unfold betaW
  rw [eval_fsum, Finset.sum_product]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  simp only [eval_smul, eval_add]
  rw [abs_mul, abs_div, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := htri a b m ha hb
  have h2 := htri a a m ha ha
  have h3 := htri b b m hb hb
  have h4 := hrho a ha b hb
  have h5 := hT3 a ha b hb
  have hr0 := eval_nonneg (rhoW_nonneg a b (R a b)) c3 R x
  set u1 := T3 x a b m - c3 a b m / sqrt n
  set u2 := T3 x a a m - c3 a a m / sqrt n
  set u3 := T3 x b b m - c3 b b m / sqrt n
  set d := Section811.rho0 x a b - R a b
  set S := T3 x a a m + T3 x b b m
  have hS : |S| ≤ T3m := (abs_add _ _).trans h5
  have k1 : |d * S / 2| ≤ (rhoW a b (R a b)).eval c3 R x * (T3m / 2) := by
    rw [abs_div, abs_mul, abs_two]
    have := mul_le_mul h4 hS (abs_nonneg _) hr0
    linarith
  have k2 : |R a b * (u2 + u3) / 2| ≤ |R a b| / 2 * ((triW a a m Tm n).eval c3 R x +
      (triW b b m Tm n).eval c3 R x) := by
    rw [abs_div, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left ((abs_add u2 u3).trans (add_le_add h2 h3)) (abs_nonneg (R a b))
    linarith
  have t1 := abs_sub (u1 - d * S / 2) (R a b * (u2 + u3) / 2)
  have t2 := abs_sub u1 (d * S / 2)
  rw [mul_comm (T3m / 2)]
  linarith

end AvgW

end Section813
end OrdinaryWildThreeHalves
