/-
  §8.13, Lemma 8.13.2, (W12): the cube line and the product lines.
  For standardized coordinates `z_a = (U_a - m_a)/s_a`, `s_a² = q_a - m_a²`, the empirical
  third mixed moment of `z` equals `T/(s_i s_j s_k)` with the raw centered third
  `T = t - m_i x_jk - m_j x_ik - m_k x_ij + 2 m_i m_j m_k`. Its deviation from a target `μ`
  is controlled by the raw cube deviation plus means and diagonal widths. With `μ = 0` (and
  `R = 0` in `standardized_cov_deviation`) this gives the two product lines of (W12).
-/
import SelfNormalized.Section813Transport

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section813

theorem seven_sq (x1 x2 x3 x4 x5 x6 x7 : ℝ) :
    (x1 + x2 + x3 + x4 + x5 + x6 + x7) ^ 2 ≤
      7 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2) := by
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x1 - x5),
    sq_nonneg (x1 - x6), sq_nonneg (x1 - x7), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4),
    sq_nonneg (x2 - x5), sq_nonneg (x2 - x6), sq_nonneg (x2 - x7), sq_nonneg (x3 - x4),
    sq_nonneg (x3 - x5), sq_nonneg (x3 - x6), sq_nonneg (x3 - x7), sq_nonneg (x4 - x5),
    sq_nonneg (x4 - x6), sq_nonneg (x4 - x7), sq_nonneg (x5 - x6), sq_nonneg (x5 - x7),
    sq_nonneg (x6 - x7)]

/-- Scale deviation: `|1 - s| ≤ |q - 1| + Mb |m|` when `s² = q - m²`. -/
theorem scale_dev {s q m Mb : ℝ} (hs : 0 ≤ s) (hq : s ^ 2 = q - m ^ 2) (hm : |m| ≤ Mb) :
    |1 - s| ≤ |q - 1| + Mb * |m| := by
  refine (one_sub_le_sq hs).trans ?_
  rw [hq, show 1 - (q - m ^ 2) = -(q - 1) + m ^ 2 by ring]
  refine (abs_add _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (sq_nonneg m)]
  have : m ^ 2 ≤ Mb * |m| := by
    rw [← sq_abs]; nlinarith [abs_nonneg m]
  linarith

set_option maxHeartbeats 4000000 in
/-- **(W12), cube line.** -/
theorem standardized_cube_deviation {t μ xij xik xjk mi mj mk qi qj qk si sj sk s0 S Mb X Mu : ℝ}
    (hs0 : 0 < s0) (hsi : s0 ≤ si) (hsj : s0 ≤ sj) (hsk : s0 ≤ sk) (hSi : si ≤ S) (hSj : sj ≤ S)
    (hqi : si ^ 2 = qi - mi ^ 2) (hqj : sj ^ 2 = qj - mj ^ 2) (hqk : sk ^ 2 = qk - mk ^ 2)
    (hmi : |mi| ≤ Mb) (hmj : |mj| ≤ Mb) (hmk : |mk| ≤ Mb)
    (hxij : |xij| ≤ X) (hxik : |xik| ≤ X) (hxjk : |xjk| ≤ X) (hμ : |μ| ≤ Mu) :
    let Kc := (1 + X + 2 * Mb ^ 2 + Mu * (1 + Mb) * (1 + S) ^ 2) / s0 ^ 3
    |(t - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk) / (si * sj * sk) - μ| ^ 2 ≤
      7 * Kc ^ 2 * ((t - μ) ^ 2 + mi ^ 2 + mj ^ 2 + mk ^ 2 +
        (qi - 1) ^ 2 + (qj - 1) ^ 2 + (qk - 1) ^ 2) := by
  intro Kc
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans hmi
  have hX : 0 ≤ X := (abs_nonneg _).trans hxij
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans hμ
  have si0 : 0 < si := hs0.trans_le hsi
  have sj0 : 0 < sj := hs0.trans_le hsj
  have sk0 : 0 < sk := hs0.trans_le hsk
  have hS : 0 ≤ S := si0.le.trans hSi
  have hapos : 0 < si * sj * sk := by positivity
  have ha : s0 ^ 3 ≤ si * sj * sk := by
    have h1 : s0 * s0 ≤ si * sj := mul_le_mul hsi hsj hs0.le si0.le
    calc s0 ^ 3 = s0 * s0 * s0 := by ring
      _ ≤ si * sj * sk := mul_le_mul h1 hsk hs0.le (by positivity)
  have di := scale_dev si0.le hqi hmi
  have dj := scale_dev sj0.le hqj hmj
  have dk := scale_dev sk0.le hqk hmk
  set ai := |mi|; set aj := |mj|; set ak := |mk|
  set bi := |qi - 1|; set bj := |qj - 1|; set bk := |qk - 1|
  set a0 := |t - μ|
  have hai : 0 ≤ ai := abs_nonneg _
  have haj : 0 ≤ aj := abs_nonneg _
  have hak : 0 ≤ ak := abs_nonneg _
  have hbi : 0 ≤ bi := abs_nonneg _
  have hbj : 0 ≤ bj := abs_nonneg _
  have hbk : 0 ≤ bk := abs_nonneg _
  have ha0 : 0 ≤ a0 := abs_nonneg _
  -- product of scales
  have hprod : |1 - si * sj * sk| ≤ |1 - si| + S * |1 - sj| + S ^ 2 * |1 - sk| := by
    have : 1 - si * sj * sk = (1 - si) + si * (1 - sj) + (si * sj) * (1 - sk) := by ring
    rw [this]
    have e1 : |si * (1 - sj)| ≤ S * |1 - sj| := by
      rw [abs_mul, abs_of_pos si0]; exact mul_le_mul_of_nonneg_right hSi (abs_nonneg _)
    have e2 : |si * sj * (1 - sk)| ≤ S ^ 2 * |1 - sk| := by
      rw [abs_mul, abs_of_pos (mul_pos si0 sj0)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [sq]; exact mul_le_mul hSi hSj sj0.le hS
    calc _ ≤ |(1 - si) + si * (1 - sj)| + |si * sj * (1 - sk)| := abs_add _ _
      _ ≤ |1 - si| + |si * (1 - sj)| + |si * sj * (1 - sk)| := by gcongr; exact abs_add _ _
      _ ≤ _ := by linarith only [e1, e2]
  have hsc : |1 - si * sj * sk| ≤ (bi + Mb * ai) + S * (bj + Mb * aj) + S ^ 2 * (bk + Mb * ak) := by
    have hj' := mul_le_mul_of_nonneg_left dj hS
    have hk' := mul_le_mul_of_nonneg_left dk (sq_nonneg S)
    linarith only [hprod, di, hj', hk']
  -- numerator
  have t1 : |mi * xjk| ≤ X * ai := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hxjk hai
  have t2 : |mj * xik| ≤ X * aj := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hxik haj
  have t3 : |mk * xij| ≤ X * ak := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hxij hak
  have t4 : |2 * mi * mj * mk| ≤ 2 * Mb ^ 2 * ai := by
    rw [show 2 * mi * mj * mk = 2 * (mj * mk) * mi by ring, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : |mj| * |mk| ≤ Mb ^ 2 := by rw [sq]; exact mul_le_mul hmj hmk (abs_nonneg _) hMb
    have h' := mul_le_mul_of_nonneg_right h hai
    calc 2 * (|mj| * |mk|) * |mi| = 2 * (|mj| * |mk| * ai) := by ring
      _ ≤ 2 * (Mb ^ 2 * ai) := by linarith only [h']
      _ = _ := by ring
  have t5 : |μ * (1 - si * sj * sk)| ≤
      Mu * ((bi + Mb * ai) + S * (bj + Mb * aj) + S ^ 2 * (bk + Mb * ak)) := by
    rw [abs_mul]; exact mul_le_mul hμ hsc (abs_nonneg _) hMu
  have num_eq : t - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk - μ * (si * sj * sk) =
      (t - μ) - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk + μ * (1 - si * sj * sk) := by ring
  have num : |t - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk - μ * (si * sj * sk)| ≤
      a0 + X * ai + X * aj + X * ak + 2 * Mb ^ 2 * ai +
        Mu * ((bi + Mb * ai) + S * (bj + Mb * aj) + S ^ 2 * (bk + Mb * ak)) := by
    rw [num_eq]
    have h1 := abs_add ((t - μ) - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk)
      (μ * (1 - si * sj * sk))
    have h2 := abs_add ((t - μ) - mi * xjk - mj * xik - mk * xij) (2 * mi * mj * mk)
    have h3 := abs_sub ((t - μ) - mi * xjk - mj * xik) (mk * xij)
    have h4 := abs_sub ((t - μ) - mi * xjk) (mj * xik)
    have h5 := abs_sub (t - μ) (mi * xjk)
    linarith only [h1, h2, h3, h4, h5, t1, t2, t3, t4, t5]
  -- coefficient domination
  set C0 := 1 + X + 2 * Mb ^ 2 + Mu * (1 + Mb) * (1 + S) ^ 2 with hC0
  set Y := a0 + ai + aj + ak + bi + bj + bk with hY
  set A := Mu * (1 + S) ^ 2 with hA
  set Bq := Mu * Mb * (1 + S) ^ 2 with hBq
  have hP : Mu * (1 + Mb) * (1 + S) ^ 2 = A + Bq := by rw [hA, hBq]; ring
  have hMM : 0 ≤ Mu * Mb := mul_nonneg hMu hMb
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bq := by positivity
  have f1 : Mu ≤ A := by
    have : A - Mu = Mu * (2 * S + S ^ 2) := by rw [hA]; ring
    have : 0 ≤ Mu * (2 * S + S ^ 2) := mul_nonneg hMu (by positivity)
    linarith
  have f2 : Mu * S ≤ A := by
    have : A - Mu * S = Mu * (1 + S + S ^ 2) := by rw [hA]; ring
    have : 0 ≤ Mu * (1 + S + S ^ 2) := mul_nonneg hMu (by positivity)
    linarith
  have f3 : Mu * S ^ 2 ≤ A := by
    have : A - Mu * S ^ 2 = Mu * (1 + 2 * S) := by rw [hA]; ring
    have : 0 ≤ Mu * (1 + 2 * S) := mul_nonneg hMu (by positivity)
    linarith
  have g1 : Mu * Mb ≤ Bq := by
    have : Bq - Mu * Mb = Mu * Mb * (2 * S + S ^ 2) := by rw [hBq]; ring
    have : 0 ≤ Mu * Mb * (2 * S + S ^ 2) := mul_nonneg hMM (by positivity)
    linarith
  have g2 : Mu * S * Mb ≤ Bq := by
    have : Bq - Mu * S * Mb = Mu * Mb * (1 + S + S ^ 2) := by rw [hBq]; ring
    have : 0 ≤ Mu * Mb * (1 + S + S ^ 2) := mul_nonneg hMM (by positivity)
    linarith
  have g3 : Mu * S ^ 2 * Mb ≤ Bq := by
    have : Bq - Mu * S ^ 2 * Mb = Mu * Mb * (1 + 2 * S) := by rw [hBq]; ring
    have : 0 ≤ Mu * Mb * (1 + 2 * S) := mul_nonneg hMM (by positivity)
    linarith
  have hMb2 : 0 ≤ Mb ^ 2 := sq_nonneg Mb
  have hC0' : C0 = 1 + X + 2 * Mb ^ 2 + (A + Bq) := by rw [hC0, hP]
  have hc_i : X + 2 * Mb ^ 2 + Mu * Mb ≤ C0 := by rw [hC0']; linarith only [g1, hA0]
  have hc_j : X + Mu * S * Mb ≤ C0 := by rw [hC0']; linarith only [g2, hA0, hMb2]
  have hc_k : X + Mu * S ^ 2 * Mb ≤ C0 := by rw [hC0']; linarith only [g3, hA0, hMb2]
  have hc_bi : Mu ≤ C0 := by rw [hC0']; linarith only [f1, hB0, hMb2, hX]
  have hc_bj : Mu * S ≤ C0 := by rw [hC0']; linarith only [f2, hB0, hMb2, hX]
  have hc_bk : Mu * S ^ 2 ≤ C0 := by rw [hC0']; linarith only [f3, hB0, hMb2, hX]
  have hc_0 : 1 ≤ C0 := by rw [hC0']; linarith only [hA0, hB0, hMb2, hX]
  have numC : a0 + X * ai + X * aj + X * ak + 2 * Mb ^ 2 * ai +
      Mu * ((bi + Mb * ai) + S * (bj + Mb * aj) + S ^ 2 * (bk + Mb * ak)) ≤ C0 * Y := by
    have e : a0 + X * ai + X * aj + X * ak + 2 * Mb ^ 2 * ai +
        Mu * ((bi + Mb * ai) + S * (bj + Mb * aj) + S ^ 2 * (bk + Mb * ak)) =
        1 * a0 + (X + 2 * Mb ^ 2 + Mu * Mb) * ai + (X + Mu * S * Mb) * aj +
          (X + Mu * S ^ 2 * Mb) * ak + Mu * bi + (Mu * S) * bj +
          (Mu * S ^ 2) * bk := by ring
    rw [e, hY]
    have k1 := mul_le_mul_of_nonneg_right hc_0 ha0
    have k2 := mul_le_mul_of_nonneg_right hc_i hai
    have k3 := mul_le_mul_of_nonneg_right hc_j haj
    have k4 := mul_le_mul_of_nonneg_right hc_k hak
    have k5 := mul_le_mul_of_nonneg_right hc_bi hbi
    have k6 := mul_le_mul_of_nonneg_right hc_bj hbj
    have k7 := mul_le_mul_of_nonneg_right hc_bk hbk
    have e2 : C0 * (a0 + ai + aj + ak + bi + bj + bk) = C0 * a0 + C0 * ai + C0 * aj + C0 * ak +
        C0 * bi + C0 * bj + C0 * bk := by ring
    rw [e2]; linarith only [k1, k2, k3, k4, k5, k6, k7]
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hKc : 0 ≤ Kc := by
    have : 0 ≤ C0 := by linarith only [hc_0]
    simp only [Kc]; positivity
  have lin : |(t - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk) / (si * sj * sk) - μ| ≤
      Kc * Y := by
    have eq : (t - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk) / (si * sj * sk) - μ =
        (t - mi * xjk - mj * xik - mk * xij + 2 * mi * mj * mk - μ * (si * sj * sk)) /
          (si * sj * sk) := by field_simp; ring
    rw [eq, abs_div, abs_of_pos hapos, div_le_iff₀ hapos]
    calc _ ≤ C0 * Y := num.trans numC
      _ = Kc * s0 ^ 3 * Y := by simp only [Kc]; field_simp; left; rw [hC0]
      _ ≤ Kc * Y * (si * sj * sk) := by
          have := mul_le_mul_of_nonneg_left ha (mul_nonneg hKc hY0)
          linarith only [this]
  have sq7 : Y ^ 2 ≤ 7 * ((t - μ) ^ 2 + mi ^ 2 + mj ^ 2 + mk ^ 2 +
      (qi - 1) ^ 2 + (qj - 1) ^ 2 + (qk - 1) ^ 2) := by
    have := seven_sq a0 ai aj ak bi bj bk
    simp only [a0, ai, aj, ak, bi, bj, bk, sq_abs] at this
    rw [hY]; exact this
  calc _ ≤ (Kc * Y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) lin 2
    _ = Kc ^ 2 * Y ^ 2 := by ring
    _ ≤ Kc ^ 2 * (7 * ((t - μ) ^ 2 + mi ^ 2 + mj ^ 2 + mk ^ 2 +
      (qi - 1) ^ 2 + (qj - 1) ^ 2 + (qk - 1) ^ 2)) := mul_le_mul_of_nonneg_left sq7 (sq_nonneg _)
    _ = _ := by ring

end Section813
end OrdinaryWildThreeHalves
