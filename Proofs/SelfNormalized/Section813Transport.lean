/-
  §8.13, Lemma 8.13.2, (W12): undoing the fitted centering and marginal scale.
  For a standardized coordinate `z_a = (U_a - m_a)/s_a` with `s_a² = q_a - m_a²` (`m_a` the half
  mean, `q_a` the raw second average), the empirical covariance deviation of `z` is controlled by
  that of the raw array plus means and diagonal widths:
  `|δ_ij(z)|² ≤ 5K² (|δ_ij(U)|² + m_i² + m_j² + (q_i-1)² + (q_j-1)²)`.
-/
import SelfNormalized.Section813Width

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section813

theorem one_sub_le_sq {s : ℝ} (hs : 0 ≤ s) : |1 - s| ≤ |1 - s ^ 2| := by
  have : |1 - s ^ 2| = |1 - s| * (1 + s) := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, abs_mul, abs_of_pos (show (0:ℝ) < 1 + s by linarith)]
  rw [this]; nlinarith [abs_nonneg (1 - s)]

theorem five_sq (x1 x2 x3 x4 x5 : ℝ) :
    (x1 + x2 + x3 + x4 + x5) ^ 2 ≤ 5 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) := by
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x1 - x5),
    sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x2 - x5), sq_nonneg (x3 - x4),
    sq_nonneg (x3 - x5), sq_nonneg (x4 - x5)]

theorem coef_bound {x1 x2 x3 x4 x5 r Mb S : ℝ} (a1 : 0 ≤ x1) (a2 : 0 ≤ x2) (a3 : 0 ≤ x3)
    (a4 : 0 ≤ x4) (a5 : 0 ≤ x5) (a6 : 0 ≤ r) (hMb : 0 ≤ Mb) (hS : 0 ≤ S) :
    x1 + Mb * x2 + r * ((x4 + Mb * x2) + S * (x5 + Mb * x3)) ≤
      (1 + Mb + r * (1 + Mb) * (1 + S)) * (x1 + x2 + x3 + x4 + x5) := by
  have e1 : 1 ≤ (1 + Mb) * (1 + S) := by nlinarith
  have e2 : Mb ≤ (1 + Mb) * (1 + S) := by nlinarith
  have e3 : S ≤ (1 + Mb) * (1 + S) := by nlinarith
  have e4 : S * Mb ≤ (1 + Mb) * (1 + S) := by nlinarith
  have inner : x4 + Mb * x2 + S * x5 + S * Mb * x3 ≤
      (1 + Mb) * (1 + S) * (x1 + x2 + x3 + x4 + x5) := by
    have h1 := mul_le_mul_of_nonneg_right e1 a4
    have h2 := mul_le_mul_of_nonneg_right e2 a2
    have h3 := mul_le_mul_of_nonneg_right e3 a5
    have h4 := mul_le_mul_of_nonneg_right e4 a3
    have h5 : 0 ≤ (1 + Mb) * (1 + S) * x1 := by positivity
    have : (1 + Mb) * (1 + S) * (x1 + x2 + x3 + x4 + x5) = (1 + Mb) * (1 + S) * x1 +
      (1 + Mb) * (1 + S) * x2 + (1 + Mb) * (1 + S) * x3 + (1 + Mb) * (1 + S) * x4 +
      (1 + Mb) * (1 + S) * x5 := by ring
    rw [this]; linarith
  have hr := mul_le_mul_of_nonneg_left inner a6
  have m2 : Mb * x2 ≤ Mb * (x1 + x2 + x3 + x4 + x5) :=
    mul_le_mul_of_nonneg_left (by linarith) hMb
  have e5 : r * ((x4 + Mb * x2) + S * (x5 + Mb * x3)) =
      r * (x4 + Mb * x2 + S * x5 + S * Mb * x3) := by ring
  have e6 : (1 + Mb + r * (1 + Mb) * (1 + S)) * (x1 + x2 + x3 + x4 + x5) =
      (x1 + x2 + x3 + x4 + x5) + Mb * (x1 + x2 + x3 + x4 + x5) +
      r * ((1 + Mb) * (1 + S) * (x1 + x2 + x3 + x4 + x5)) := by ring
  rw [e5, e6]; linarith

/-- **(W12), covariance line.** -/
theorem standardized_cov_deviation {cU R mi mj qi qj si sj s0 S Mb : ℝ}
    (hs0 : 0 < s0) (hsi : s0 ≤ si) (hsj : s0 ≤ sj) (hSi : si ≤ S)
    (hqi : si ^ 2 = qi - mi ^ 2) (hqj : sj ^ 2 = qj - mj ^ 2)
    (hmi : |mi| ≤ Mb) (hmj : |mj| ≤ Mb) :
    let K := (1 + Mb + |R| * (1 + Mb) * (1 + S)) / s0 ^ 2
    |(cU - mi * mj) / (si * sj) - R| ≤
        K * (|cU - R| + |mi| + |mj| + |qi - 1| + |qj - 1|) ∧
    |(cU - mi * mj) / (si * sj) - R| ^ 2 ≤
        5 * K ^ 2 * ((cU - R) ^ 2 + mi ^ 2 + mj ^ 2 + (qi - 1) ^ 2 + (qj - 1) ^ 2) := by
  intro K
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans hmi
  have hS : 0 ≤ S := hs0.le.trans (hsi.trans hSi)
  have si0 : 0 < si := hs0.trans_le hsi
  have sj0 : 0 < sj := hs0.trans_le hsj
  have ha : s0 ^ 2 ≤ si * sj := by nlinarith
  have hapos : 0 < si * sj := mul_pos si0 sj0
  have hK : 0 ≤ K := by positivity
  -- each scale deviation
  have dsc : ∀ {s q m : ℝ}, 0 ≤ s → s ^ 2 = q - m ^ 2 → |m| ≤ Mb →
      |1 - s| ≤ |q - 1| + Mb * |m| := by
    intro s q m hs hq hm
    refine (one_sub_le_sq hs).trans ?_
    rw [hq, show 1 - (q - m ^ 2) = -(q - 1) + m ^ 2 by ring]
    refine (abs_add _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (sq_nonneg m)]
    have : m ^ 2 ≤ Mb * |m| := by
      rw [← sq_abs]; nlinarith [abs_nonneg m]
    linarith
  have di := dsc si0.le hqi hmi
  have dj := dsc sj0.le hqj hmj
  have hprod : |1 - si * sj| ≤ |1 - si| + S * |1 - sj| := by
    have : 1 - si * sj = (1 - si) + si * (1 - sj) := by ring
    rw [this]
    refine (abs_add _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_of_pos si0]
    exact mul_le_mul_of_nonneg_right hSi (abs_nonneg _)
  have num : |(cU - R) - mi * mj + R * (1 - si * sj)| ≤
      |cU - R| + Mb * |mi| + |R| * ((|qi - 1| + Mb * |mi|) + S * (|qj - 1| + Mb * |mj|)) := by
    have h1 : |mi * mj| ≤ Mb * |mi| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hmj (abs_nonneg _)
    have h2 : |R * (1 - si * sj)| ≤ |R| * ((|qi - 1| + Mb * |mi|) + S * (|qj - 1| + Mb * |mj|)) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact hprod.trans (add_le_add di (mul_le_mul_of_nonneg_left dj hS))
    calc _ ≤ |(cU - R) - mi * mj| + |R * (1 - si * sj)| := abs_add _ _
      _ ≤ |cU - R| + |mi * mj| + |R * (1 - si * sj)| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  have eq : (cU - mi * mj) / (si * sj) - R = ((cU - R) - mi * mj + R * (1 - si * sj)) / (si * sj) := by
    field_simp; ring
  set X := |cU - R| + |mi| + |mj| + |qi - 1| + |qj - 1| with hX
  have hX0 : 0 ≤ X := by positivity
  have lin : |(cU - mi * mj) / (si * sj) - R| ≤ K * X := by
    rw [eq, abs_div, abs_of_pos hapos, div_le_iff₀ hapos]
    have bnum := coef_bound (abs_nonneg (cU - R)) (abs_nonneg mi) (abs_nonneg mj)
      (abs_nonneg (qi - 1)) (abs_nonneg (qj - 1)) (abs_nonneg R) hMb hS
    rw [← hX] at bnum
    calc _ ≤ _ := num
      _ ≤ (1 + Mb + |R| * (1 + Mb) * (1 + S)) * X := bnum
      _ = K * s0 ^ 2 * X := by simp only [K]; field_simp
      _ ≤ K * X * (si * sj) := by nlinarith [mul_nonneg hK hX0]
  refine ⟨lin, ?_⟩
  have sq5 : X ^ 2 ≤ 5 * ((cU - R) ^ 2 + mi ^ 2 + mj ^ 2 + (qi - 1) ^ 2 + (qj - 1) ^ 2) := by
    have := five_sq |cU - R| |mi| |mj| |qi - 1| |qj - 1|
    simp only [sq_abs] at this
    rw [hX]; exact this
  calc |(cU - mi * mj) / (si * sj) - R| ^ 2 ≤ (K * X) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) lin 2
    _ = K ^ 2 * X ^ 2 := by ring
    _ ≤ K ^ 2 * (5 * ((cU - R) ^ 2 + mi ^ 2 + mj ^ 2 + (qi - 1) ^ 2 + (qj - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left sq5 (sq_nonneg _)
    _ = _ := by ring

end Section813
end OrdinaryWildThreeHalves
