/-
  GAP 6, part 8: the covariance linearization width `covLin` as a row-quadratic width.
  First part: the entrywise remainder `w3Ent` is at most squares of the row sums
  `E_jl = Σᵢ (wᵢ² − 1) cW_ijl` and of `L_j = linW (colA x j) w` (on good weights).
-/
import SelfNormalized.Section814EdgeDet

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Row function of `E_jl`. -/
def eRow (x : Rows n p) (j l : Fin p) (i : Fin n) (y : ℝ) : ℝ := (y ^ 2 - 1) * cW x i j l

theorem rho_eW_le (x : Rows n p) (w : Vec n) (j l : Fin p) (hj : 0 < Q0 x j j)
    (hl : 0 < Q0 x l l) (hej : |eW x w j j| ≤ 1 / 2) (hel : |eW x w l l| ≤ 1 / 2) :
    |rho0 x j l + eW x w j l| ≤ 3 / 2 := by
  have sjj : Real.sqrt (Q0 x j j * Q0 x j j) = Q0 x j j := Real.sqrt_mul_self hj.le
  have sll : Real.sqrt (Q0 x l l * Q0 x l l) = Q0 x l l := Real.sqrt_mul_self hl.le
  have hjl : 0 < Real.sqrt (Q0 x j j * Q0 x l l) := Real.sqrt_pos.mpr (mul_pos hj hl)
  have hsq : Real.sqrt (Q0 x j j * Q0 x l l) ^ 2 = Q0 x j j * Q0 x l l :=
    Real.sq_sqrt (mul_pos hj hl).le
  have e1 : rho0 x j l + eW x w j l = Qw x w j l / Real.sqrt (Q0 x j j * Q0 x l l) := by
    unfold rho0 eW; ring
  have ej : Qw x w j j = Q0 x j j * (1 + eW x w j j) := by
    unfold eW; rw [sjj]; field_simp
  have el : Qw x w l l = Q0 x l l * (1 + eW x w l l) := by
    unfold eW; rw [sll]; field_simp
  have cs : Qw x w j l ^ 2 ≤ Qw x w j j * Qw x w l l := by
    unfold Qw
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => dev (resample x w) i j)
      (fun i => dev (resample x w) i l)
    simpa [sq] using this
  have hb1 : 0 ≤ 1 + eW x w j j := by linarith [neg_abs_le (eW x w j j)]
  have hb2 : 0 ≤ 1 + eW x w l l := by linarith [neg_abs_le (eW x w l l)]
  have hb1' : 1 + eW x w j j ≤ 3 / 2 := by linarith [le_abs_self (eW x w j j)]
  have hb2' : 1 + eW x w l l ≤ 3 / 2 := by linarith [le_abs_self (eW x w l l)]
  have key : (rho0 x j l + eW x w j l) ^ 2 ≤ (3 / 2) ^ 2 := by
    rw [e1, div_pow, hsq, div_le_iff₀ (mul_pos hj hl)]
    calc Qw x w j l ^ 2 ≤ Qw x w j j * Qw x w l l := cs
      _ = Q0 x j j * Q0 x l l * ((1 + eW x w j j) * (1 + eW x w l l)) := by rw [ej, el]; ring
      _ ≤ Q0 x j j * Q0 x l l * ((3 / 2) * (3 / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hj hl).le
          exact mul_le_mul hb1' hb2' hb2 (by norm_num)
      _ = (3 / 2) ^ 2 * (Q0 x j j * Q0 x l l) := by ring
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((rho0 x j l + eW x w j l) ^ 2) ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt key
    _ = 3 / 2 := Real.sqrt_sq (by norm_num)

theorem muW_eq (x : Rows n p) (w : Vec n) (j l : Fin p) (hn : 0 < n) (hj : 0 < Q0 x j j)
    (hl : 0 < Q0 x l l) :
    muW x w j l = -(linW (colA x j) w * linW (colA x l) w) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hQ : ∀ j, Q0 x j j = ∑ k, dev x k j ^ 2 := fun j => by unfold Q0; simp [sq]
  have hsj : 0 < Real.sqrt (Q0 x j j) := Real.sqrt_pos.mpr hj
  have hsl : 0 < Real.sqrt (Q0 x l l) := Real.sqrt_pos.mpr hl
  unfold muW wMean linW colA
  rw [Real.sqrt_mul hj.le, ← hQ j, ← hQ l]
  have e : ∀ j, ∑ i, dev x i j / Real.sqrt (Q0 x j j) * w i =
      (∑ k, w k * dev x k j) / Real.sqrt (Q0 x j j) := fun j => by
    rw [Finset.sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [e j, e l]
  field_simp
  ring

theorem sq_add_le2 (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

theorem prod_sq_le {u v N : ℝ} (hN : 0 < N) (hv : v ^ 2 ≤ N / 4) :
    (-(u * v) / N) ^ 2 ≤ u ^ 2 / (4 * N) := by
  rw [div_pow, neg_sq, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left hv (sq_nonneg u)
  have h2 : u ^ 2 * v ^ 2 * (4 * N) ≤ u ^ 2 * (N / 4) * (4 * N) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  calc u ^ 2 * v ^ 2 * (4 * N) ≤ u ^ 2 * (N / 4) * (4 * N) := h2
    _ = u ^ 2 * N ^ 2 := by ring

theorem amgm_abs3 (a b c : ℝ) : |a| * (|b| + |c|) / 2 ≤ a ^ 2 / 2 + (b ^ 2 + c ^ 2) / 4 := by
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_abs a, sq_abs b, sq_abs c]

/-- Real-number core of `w3Ent_le`. -/
theorem w3Ent_real {a b c Ea Eb Ec Lj Ll r N : ℝ} (hN : 0 < N)
    (ha : a = Ea + -(Lj * Ll) / N) (hb : b = Eb + -(Lj * Lj) / N) (hc : c = Ec + -(Ll * Ll) / N)
    (hLj : Lj ^ 2 ≤ N / 4) (hLl : Ll ^ 2 ≤ N / 4) (hρ : |r + a| ≤ 3 / 2) :
    |a| * (|b| + |c|) / 2 + 8 * |r + a| * (b ^ 2 + c ^ 2) + |-(Lj * Ll) / N| +
        |r| * (|-(Lj * Lj) / N| + |-(Ll * Ll) / N|) / 2 ≤
      Ea ^ 2 + 26 * (Eb ^ 2 + Ec ^ 2) + (8 + |r|) * (Lj ^ 2 + Ll ^ 2) / N := by
  have q1 := prod_sq_le (u := Lj) hN hLl
  have q2 := prod_sq_le (u := Lj) hN hLj
  have q3 := prod_sq_le (u := Ll) hN hLl
  have sa : a ^ 2 ≤ 2 * Ea ^ 2 + 2 * (Lj ^ 2 / (4 * N)) := by
    rw [ha]; linarith only [sq_add_le2 Ea (-(Lj * Ll) / N), q1]
  have sb : b ^ 2 ≤ 2 * Eb ^ 2 + 2 * (Lj ^ 2 / (4 * N)) := by
    rw [hb]; linarith only [sq_add_le2 Eb (-(Lj * Lj) / N), q2]
  have sc : c ^ 2 ≤ 2 * Ec ^ 2 + 2 * (Ll ^ 2 / (4 * N)) := by
    rw [hc]; linarith only [sq_add_le2 Ec (-(Ll * Ll) / N), q3]
  have t1 := amgm_abs3 a b c
  have hbc : 0 ≤ b ^ 2 + c ^ 2 := by positivity
  have t2 : 8 * |r + a| * (b ^ 2 + c ^ 2) ≤ 12 * (b ^ 2 + c ^ 2) := by
    have := mul_le_mul_of_nonneg_right hρ hbc
    linarith only [this]
  have t3 : |-(Lj * Ll) / N| ≤ (Lj ^ 2 + Ll ^ 2) / (2 * N) := by
    rw [abs_div, abs_neg, abs_of_pos hN, abs_mul, div_le_div_iff₀ hN (by positivity)]
    nlinarith [sq_nonneg (|Lj| - |Ll|), sq_abs Lj, sq_abs Ll]
  have t4 : |-(Lj * Lj) / N| + |-(Ll * Ll) / N| = (Lj ^ 2 + Ll ^ 2) / N := by
    rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hN, abs_mul_self, abs_mul_self]
    ring
  rw [t4]
  set X := (Lj ^ 2 + Ll ^ 2) / N with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : (Lj ^ 2 + Ll ^ 2) / (2 * N) = X / 2 := by rw [hX, div_div, mul_comm N 2]
  have e7 : Lj ^ 2 / (4 * N) + Ll ^ 2 / (4 * N) = X / 4 := by
    rw [hX, div_div, mul_comm N 4, ← add_div]
  have e2 : Lj ^ 2 / (4 * N) ≤ X / 4 := by
    rw [hX, div_div, show N * 4 = 4 * N by ring]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg Ll]) (by positivity)
  have e3 : Ll ^ 2 / (4 * N) ≤ X / 4 := by
    rw [hX, div_div, show N * 4 = 4 * N by ring]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg Lj]) (by positivity)
  have e5 : (8 + |r|) * (Lj ^ 2 + Ll ^ 2) / N = 8 * X + |r| * X := by rw [hX]; ring
  have e6 : |r| * X / 2 ≤ |r| * X := by have := mul_nonneg (abs_nonneg r) hX0; linarith
  rw [e5]
  rw [e1] at t3
  linarith only [t1, t2, t3, sa, sb, sc, e2, e7, e6, sq_nonneg Ea, sq_nonneg Eb, sq_nonneg Ec,
    hX0]

/-- **Entrywise remainder by squares.** On good weights (`|eW_jj| ≤ 1/2`, `L_j² ≤ n/4`). -/
theorem w3Ent_le (x : Rows n p) (w : Vec n) (j l : Fin p) (hn : 0 < n) (hj : 0 < Q0 x j j)
    (hl : 0 < Q0 x l l) (hej : |eW x w j j| ≤ 1 / 2) (hel : |eW x w l l| ≤ 1 / 2)
    (hLj : linW (colA x j) w ^ 2 ≤ n / 4) (hLl : linW (colA x l) w ^ 2 ≤ n / 4) :
    w3Ent x w j l ≤ (∑ i, eRow x j l i (w i)) ^ 2 +
      26 * ((∑ i, eRow x j j i (w i)) ^ 2 + (∑ i, eRow x l l i (w i)) ^ 2) +
      (8 + |rho0 x j l|) * (linW (colA x j) w ^ 2 + linW (colA x l) w ^ 2) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : ∀ a b, eW x w a b = ∑ i, eRow x a b i (w i) + muW x w a b := fun a b => by
    rw [eW_split x w a b hn]; rfl
  have ha := hE j l
  have hb := hE j j
  have hc := hE l l
  rw [muW_eq x w j l hn hj hl] at ha
  rw [muW_eq x w j j hn hj hj] at hb
  rw [muW_eq x w l l hn hl hl] at hc
  have hrho := rho_eW_le x w j l hj hl hej hel
  have h := w3Ent_real hn' ha hb hc hLj hLl hrho
  unfold w3Ent
  rw [muW_eq x w j l hn hj hl, muW_eq x w j j hn hj hj, muW_eq x w l l hn hl hl]
  exact h

/-- Weights of the entrywise squares. -/
def covWt (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) (t : Fin p × Fin p × Fin 5) : ℝ :=
  |H t.1 t.2.1| / 2 * ![1, 26, 26, (8 + |rho0 x t.1 t.2.1|) / n, (8 + |rho0 x t.1 t.2.1|) / n] t.2.2

/-- Row functions of the entrywise squares. -/
def covRow (x : Rows n p) (t : Fin p × Fin p × Fin 5) : Fin n → ℝ → ℝ :=
  ![eRow x t.1 t.2.1, eRow x t.1 t.1, eRow x t.2.1 t.2.1, lRow x t.1, lRow x t.2.1] t.2.2

theorem covWt_nonneg (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) (t : Fin p × Fin p × Fin 5) :
    0 ≤ covWt x H t := by
  obtain ⟨a, b, q⟩ := t
  unfold covWt
  have h0 : 0 ≤ |H a b| / 2 := by positivity
  refine mul_nonneg h0 ?_
  have hr := abs_nonneg (rho0 x a b)
  fin_cases q <;> simp <;> positivity

/-- **First part of `covLin` as a row-quadratic width.** -/
theorem covEnt_rq (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) (w : Vec n) (hn : 0 < n)
    (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (hL : ∀ j, linW (colA x j) w ^ 2 ≤ n / 4) :
    (∑ j, ∑ l, |H j l| * w3Ent x w j l) / 2 ≤
      rqFull (fun _ _ => 0) (fun t i y => Real.sqrt (covWt x H t) * covRow x t i y) w := by
  unfold rqFull
  simp only [sum_const_zero, zero_add]
  have e : ∀ t : Fin p × Fin p × Fin 5, (∑ i, Real.sqrt (covWt x H t) * covRow x t i (w i)) ^ 2 =
      covWt x H t * (∑ i, covRow x t i (w i)) ^ 2 := fun t => by
    rw [← mul_sum, mul_pow, Real.sq_sqrt (covWt_nonneg x H t)]
  simp only [e]
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_le_sum fun l _ => ?_
  rw [Fin.sum_univ_five]
  have h := w3Ent_le x w j l hn (hQ j) (hQ l) (he j) (he l) (hL j) (hL l)
  have hH := abs_nonneg (H j l)
  simp only [covWt, covRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
  rw [← linW_rows, ← linW_rows]
  have := mul_le_mul_of_nonneg_left h hH
  have e2 : |H j l| * ((∑ i, eRow x j l i (w i)) ^ 2 +
      26 * ((∑ i, eRow x j j i (w i)) ^ 2 + (∑ i, eRow x l l i (w i)) ^ 2) +
      (8 + |rho0 x j l|) * (linW (colA x j) w ^ 2 + linW (colA x l) w ^ 2) / n) / 2 =
      |H j l| / 2 * 1 * (∑ i, eRow x j l i (w i)) ^ 2 +
      |H j l| / 2 * 26 * (∑ i, eRow x j j i (w i)) ^ 2 +
      |H j l| / 2 * 26 * (∑ i, eRow x l l i (w i)) ^ 2 +
      |H j l| / 2 * ((8 + |rho0 x j l|) / n) * linW (colA x j) w ^ 2 +
      |H j l| / 2 * ((8 + |rho0 x j l|) / n) * linW (colA x l) w ^ 2 := by ring
  linarith

end Section811
end OrdinaryWildThreeHalves
