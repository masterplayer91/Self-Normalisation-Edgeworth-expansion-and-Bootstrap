/-
  §8.13.1 crossing at rate D²/n: the additional diagonal tilt of Lemma 8.13.3 on the original side.
  * `cut_quad_mgf`: the row moment generating function of `a·cut_H(y_j) + b(cut_H(y_j)² − 1)`
    is at most `exp(u)` with `u = a²/2 + |a|M/H³ + |b|M/H² + (2|a||b| + b²/2 + 4B(|a|³ + |b|³(H²+1)))(1+M)`.
-/
import SelfNormalized.Section813CutConc

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

theorem cube_add_le (u v : ℝ) : |u + v| ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
  have h := abs_add u v
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  calc |u + v| ^ 3 ≤ (|u| + |v|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
    _ ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
        nlinarith [mul_nonneg hu hv, mul_nonneg (mul_nonneg hu hv) (sq_nonneg (|u| - |v|)),
          sq_nonneg (|u| - |v|), mul_nonneg hu (sq_nonneg (|u| - |v|)),
          mul_nonneg hv (sq_nonneg (|u| - |v|))]

set_option maxHeartbeats 2000000 in
/-- **Row mgf with the additional diagonal term.** -/
theorem cut_quad_mgf {p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K H a b L : ℝ}
    (data : dataClass P M κ K) (j : Fin p) (hH : 0 < H)
    (lev : ∀ y : ℝ, |a * cut H y + b * (cut H y ^ 2 - 1)| ≤ L) :
    (∫ x, exp (a * cut H (x j) + b * (cut H (x j) ^ 2 - 1)) ∂(P : Measure (Vec p))) ≤
      exp (a ^ 2 / 2 + |a| * (M / H ^ 3) + |b| * (M / H ^ 2) +
        (2 * |a| * |b| + b ^ 2 / 2 + 4 * ((4 + exp 1) * exp L) *
          (|a| ^ 3 + |b| ^ 3 * (H ^ 2 + 1))) * (1 + M)) := by
  set μ : Measure (Vec p) := (P : Measure (Vec p))
  set X : Vec p → ℝ := fun x => x j
  set Y : Vec p → ℝ := fun x => cut H (x j)
  have xm : Measurable X := measurable_pi_apply _
  have ym : Measurable Y := (cut_measurable _).comp xm
  have yb : ∀ x, |Y x| ≤ H := fun x => abs_cut_cap hH.le _
  have yi : Integrable Y μ := int_bdd _ ym yb
  have x4i : Integrable (fun x => X x ^ 4) μ := (data.1 j).2.2.1
  have x4M : (∫ x, X x ^ 4 ∂μ) ≤ M := (data.1 j).2.2.2
  have xi2 : Integrable (fun x => X x ^ 2) μ := by
    apply ((integrable_const (1:ℝ)).add x4i).mono' (xm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    show |x j ^ 2| ≤ 1 + x j ^ 4
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (x j ^ 2 - 1), sq_nonneg (x j ^ 2)]
  have xi := ((memLp_two_iff_integrable_sq xm.aestronglyMeasurable).mpr xi2).integrable one_le_two
  have yi2 : Integrable (fun x => Y x ^ 2) μ := int_bdd _ (ym.pow_const 2) (V := H ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (yb x) 2
  have bi : Integrable (fun x => 1 + X x ^ 4) μ := (integrable_const _).add x4i
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => by positivity) x4M
  -- first moment
  have mu : |∫ x, Y x ∂μ| ≤ M / H ^ 3 := by
    have all := norm_integral_le_of_norm_le (f := fun x => Y x - X x) (x4i.div_const (H ^ 3))
      (ae_of_all μ fun x => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact cut_remainder_fourth hH _)
    rw [integral_sub yi xi, show (∫ x, X x ∂μ) = 0 from (data.1 j).1, sub_zero, Real.norm_eq_abs,
      integral_div] at all
    exact all.trans (div_le_div_of_nonneg_right x4M (by positivity))
  -- second moment
  have sq_gap : ∀ x, |X x ^ 2 - Y x ^ 2| ≤ X x ^ 4 / H ^ 2 := by
    intro x
    simp only [X, Y, cut]
    split_ifs with h
    · simp; positivity
    · push_neg at h
      have h2 : H ^ 2 ≤ x j ^ 2 := by
        have := pow_le_pow_left₀ hH.le h.le 2; rwa [sq_abs] at this
      rw [show (0:ℝ) ^ 2 = 0 by norm_num, sub_zero, abs_of_nonneg (sq_nonneg _),
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x j)]
  have m2 : |(∫ x, Y x ^ 2 ∂μ) - 1| ≤ M / H ^ 2 := by
    have e1 : (∫ x, X x ^ 2 ∂μ) = 1 := (data.1 j).2.1
    have all := norm_integral_le_of_norm_le (f := fun x => X x ^ 2 - Y x ^ 2)
      (x4i.div_const (H ^ 2)) (ae_of_all μ fun x => by rw [Real.norm_eq_abs]; exact sq_gap x)
    rw [integral_sub xi2 yi2, e1, Real.norm_eq_abs, integral_div, abs_sub_comm] at all
    exact all.trans (div_le_div_of_nonneg_right x4M (by positivity))
  have e2 : (∫ x, Y x ^ 2 ∂μ) ≤ 1 := by
    refine (integral_mono yi2 xi2 fun x => ?_).trans_eq (data.1 j).2.1
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le H (x j)) 2
  -- pointwise bound
  set B' := (4 + exp 1) * exp L
  have hB' : 0 ≤ B' := by positivity
  set Ccoef := 2 * |a| * |b| + b ^ 2 / 2 + 4 * B' * (|a| ^ 3 + |b| ^ 3 * (H ^ 2 + 1))
  have hC : 0 ≤ Ccoef := by positivity
  have row : ∀ x, exp (a * Y x + b * (Y x ^ 2 - 1)) ≤
      1 + a * Y x + b * (Y x ^ 2 - 1) + a ^ 2 / 2 * Y x ^ 2 + Ccoef * (1 + X x ^ 4) := by
    intro x
    set z := a * Y x + b * (Y x ^ 2 - 1)
    have tay := complex_quadratic_remainder (z : ℂ)
    have common : (Complex.exp (z : ℂ) - (1 + (z : ℂ) + (z : ℂ) ^ 2 / 2)) =
        ((exp z - (1 + z + z ^ 2 / 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [common, Complex.norm_real, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at tay
    have hz : |z| ≤ L := lev (x j)
    have t1 : exp z - (1 + z + z ^ 2 / 2) ≤ B' * |z| ^ 3 :=
      ((le_abs_self _).trans tay).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) (by positivity)) (by positivity))
    -- facts on Y
    have y2 : Y x ^ 2 ≤ X x ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le H (x j)) 2
    have hX4 : 0 ≤ X x ^ 4 := by positivity
    have y4 : Y x ^ 4 ≤ X x ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le H (x j)) 4
      rwa [show |Y x| ^ 4 = Y x ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
        show |x j| ^ 4 = X x ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at this
    have yabs : |Y x| ≤ 1 + X x ^ 4 := by
      have := abs_cut_le H (x j)
      have hx : |x j| ≤ 1 + x j ^ 4 := by
        rcases le_total (|x j|) 1 with h | h
        · have : 0 ≤ x j ^ 4 := by positivity
          linarith
        · have h4 : |x j| ≤ |x j| ^ 4 := by
            calc |x j| = |x j| ^ 1 := (pow_one _).symm
              _ ≤ |x j| ^ 4 := pow_le_pow_right₀ h (by norm_num)
          rw [show |x j| ^ 4 = x j ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h4
          linarith
      exact this.trans hx
    have y3 : |Y x| ^ 3 ≤ 1 + X x ^ 4 := by
      rcases le_total (|Y x|) 1 with h | h
      · have : |Y x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
        linarith
      · have : |Y x| ^ 3 ≤ |Y x| ^ 4 := pow_le_pow_right₀ h (by norm_num)
        rw [show |Y x| ^ 4 = Y x ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at this
        linarith
    have yq : (Y x ^ 2 - 1) ^ 2 ≤ 1 + X x ^ 4 := by nlinarith [sq_nonneg (Y x)]
    have yq3 : |Y x ^ 2 - 1| ^ 3 ≤ (H ^ 2 + 1) * (1 + X x ^ 4) := by
      have hb : |Y x ^ 2 - 1| ≤ H ^ 2 + 1 := by
        have : Y x ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (yb x) 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Y x)]
      calc |Y x ^ 2 - 1| ^ 3 = |Y x ^ 2 - 1| * (Y x ^ 2 - 1) ^ 2 := by
            rw [pow_succ', sq_abs]
        _ ≤ (H ^ 2 + 1) * (1 + X x ^ 4) :=
            mul_le_mul hb yq (sq_nonneg _) (by positivity)
    have ymix : |Y x * (Y x ^ 2 - 1)| ≤ 2 * (1 + X x ^ 4) := by
      rw [abs_mul]
      have : |Y x ^ 2 - 1| ≤ |Y x| ^ 2 + 1 := by
        rw [sq_abs]; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
      calc |Y x| * |Y x ^ 2 - 1| ≤ |Y x| * (|Y x| ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |Y x| ^ 3 + |Y x| := by ring
        _ ≤ 2 * (1 + X x ^ 4) := by linarith
    -- z² and |z|³
    have hz2 : z ^ 2 ≤ a ^ 2 * Y x ^ 2 + 4 * |a| * |b| * (1 + X x ^ 4) + b ^ 2 * (1 + X x ^ 4) := by
      have e : z ^ 2 = a ^ 2 * Y x ^ 2 + 2 * (a * b) * (Y x * (Y x ^ 2 - 1)) +
          b ^ 2 * (Y x ^ 2 - 1) ^ 2 := by simp only [z]; ring
      have h1 : 2 * (a * b) * (Y x * (Y x ^ 2 - 1)) ≤ 4 * |a| * |b| * (1 + X x ^ 4) := by
        have := le_abs_self (2 * (a * b) * (Y x * (Y x ^ 2 - 1)))
        rw [abs_mul, abs_mul, abs_mul, abs_two] at this
        have h2 := mul_le_mul_of_nonneg_left ymix (by positivity : 0 ≤ 2 * (|a| * |b|))
        linarith
      have h3 := mul_le_mul_of_nonneg_left yq (sq_nonneg b)
      linarith
    have hz3 : |z| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3 * (H ^ 2 + 1)) * (1 + X x ^ 4) := by
      have := cube_add_le (a * Y x) (b * (Y x ^ 2 - 1))
      rw [abs_mul, abs_mul, mul_pow, mul_pow] at this
      have h1 := mul_le_mul_of_nonneg_left y3 (by positivity : 0 ≤ |a| ^ 3)
      have h2 := mul_le_mul_of_nonneg_left yq3 (by positivity : 0 ≤ |b| ^ 3)
      nlinarith
    have hB3 := mul_le_mul_of_nonneg_left hz3 hB'
    simp only [Ccoef]
    have hzdef : z = a * Y x + b * (Y x ^ 2 - 1) := rfl
    clear_value z B'
    subst hzdef
    nlinarith [t1, hz2, hB3]
  -- integrate
  have zm : Measurable fun x => a * Y x + b * (Y x ^ 2 - 1) :=
    (measurable_const.mul ym).add (measurable_const.mul ((ym.pow_const 2).sub_const 1))
  have ei : Integrable (fun x => exp (a * Y x + b * (Y x ^ 2 - 1))) μ :=
    int_bdd _ zm.exp (V := exp L) fun x => by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr ((le_abs_self _).trans (lev (x j)))
  have Ri : Integrable (fun x => 1 + a * Y x + b * (Y x ^ 2 - 1) + a ^ 2 / 2 * Y x ^ 2 +
      Ccoef * (1 + X x ^ 4)) μ :=
    ((((integrable_const 1).add (yi.const_mul a)).add ((yi2.sub (integrable_const 1)).const_mul b)).add
      (yi2.const_mul _)).add (bi.const_mul _)
  have one := integral_mono ei Ri row
  have I0 : Integrable (fun x => (1:ℝ) + a * Y x) μ := (integrable_const 1).add (yi.const_mul a)
  have Ib : Integrable (fun x => b * (Y x ^ 2 - 1)) μ := (yi2.sub (integrable_const 1)).const_mul b
  have I1 : Integrable (fun x => 1 + a * Y x + b * (Y x ^ 2 - 1)) μ := I0.add Ib
  have Ia : Integrable (fun x => a ^ 2 / 2 * Y x ^ 2) μ := yi2.const_mul _
  have I2 : Integrable (fun x => 1 + a * Y x + b * (Y x ^ 2 - 1) + a ^ 2 / 2 * Y x ^ 2) μ := I1.add Ia
  have Ic : Integrable (fun x => Ccoef * (1 + X x ^ 4)) μ := bi.const_mul _
  have hR : (∫ x, (1 + a * Y x + b * (Y x ^ 2 - 1) + a ^ 2 / 2 * Y x ^ 2 + Ccoef * (1 + X x ^ 4)) ∂μ) =
      1 + a * (∫ x, Y x ∂μ) + b * ((∫ x, Y x ^ 2 ∂μ) - 1) + a ^ 2 / 2 * (∫ x, Y x ^ 2 ∂μ) +
        Ccoef * (1 + ∫ x, X x ^ 4 ∂μ) := by
    have e1 := integral_add (f := fun x => 1 + a * Y x + b * (Y x ^ 2 - 1) + a ^ 2 / 2 * Y x ^ 2)
      (g := fun x => Ccoef * (1 + X x ^ 4)) I2 Ic
    have e2 := integral_add (f := fun x => 1 + a * Y x + b * (Y x ^ 2 - 1))
      (g := fun x => a ^ 2 / 2 * Y x ^ 2) I1 Ia
    have e3 := integral_add (f := fun x => (1:ℝ) + a * Y x) (g := fun x => b * (Y x ^ 2 - 1)) I0 Ib
    have e4 := integral_add (f := fun _ => (1:ℝ)) (g := fun x => a * Y x) (integrable_const 1)
      (yi.const_mul a)
    have e5 : (∫ x, b * (Y x ^ 2 - 1) ∂μ) = b * ((∫ x, Y x ^ 2 ∂μ) - 1) := by
      rw [MeasureTheory.integral_const_mul, integral_sub yi2 (integrable_const 1)]; simp
    have e6 : (∫ x, Ccoef * (1 + X x ^ 4) ∂μ) = Ccoef * (1 + ∫ x, X x ^ 4 ∂μ) := by
      rw [MeasureTheory.integral_const_mul, integral_add (integrable_const 1) x4i]; simp
    simp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4, e5, e6, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    simp
  rw [hR] at one
  have k1 : a * (∫ x, Y x ∂μ) ≤ |a| * (M / H ^ 3) := by
    have := le_abs_self (a * ∫ x, Y x ∂μ)
    rw [abs_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left mu (abs_nonneg _))
  have k2 : b * ((∫ x, Y x ^ 2 ∂μ) - 1) ≤ |b| * (M / H ^ 2) := by
    have := le_abs_self (b * ((∫ x, Y x ^ 2 ∂μ) - 1))
    rw [abs_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left m2 (abs_nonneg _))
  have k3 : a ^ 2 / 2 * (∫ x, Y x ^ 2 ∂μ) ≤ a ^ 2 / 2 * 1 :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have k4 : Ccoef * (1 + ∫ x, X x ^ 4 ∂μ) ≤ Ccoef * (1 + M) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  refine one.trans ?_
  refine le_trans ?_ (Real.add_one_le_exp _)
  clear_value Ccoef B'
  linarith [k1, k2, k3, k4]

end Section813
end OrdinaryWildThreeHalves
