/-
  (W3), step 1: the Taylor bound for a normalized correlation entry. For `|b|, |c| ≤ 1/2`,
  `(ρ + a)/√((1+b)(1+c)) = ρ + a - ρ(b+c)/2 + O(|a|(|b|+|c|) + |ρ+a|(b²+c²))`
  (`corr_ratio_lin`). With `ρ = ρⱼₗ`, `a = eⱼₗ`, `b = eⱼⱼ`, `c = eₗₗ` this linearizes the
  empirical correlation `Qⱼₗ/√(QⱼⱼQₗₗ)` around the base correlation.
-/
import SelfNormalized.Section813Assembly

open Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem inv_sqrt_lin {b : ℝ} (hb : |b| ≤ 1 / 2) :
    |1 / Real.sqrt (1 + b) - (1 - b / 2)| ≤ 3 * b ^ 2 := by
  have hb' := abs_le.mp hb
  have h1 : 0 < 1 + b := by linarith
  set u := 1 / Real.sqrt (1 + b)
  have hs : 0 < Real.sqrt (1 + b) := Real.sqrt_pos.mpr h1
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 * (1 + b) = 1 := by
    simp only [u, div_pow, one_pow, Real.sq_sqrt h1.le]; field_simp
  set v := 1 - b / 2
  have hv : 3 / 4 ≤ v := by simp only [v]; linarith
  have key : (u - v) * (u + v) * (1 + b) = b ^ 2 * (3 - b) / 4 := by
    have : (u - v) * (u + v) * (1 + b) = u ^ 2 * (1 + b) - v ^ 2 * (1 + b) := by ring
    rw [this, hu2]; simp only [v]; ring
  have huv : 3 / 4 ≤ u + v := by linarith
  have hnum : |b ^ 2 * (3 - b) / 4| ≤ b ^ 2 * (7 / 8) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg b), abs_of_pos (by linarith : (0:ℝ) < 3 - b)]
    norm_num
    nlinarith [sq_nonneg b]
  have hden : 3 / 8 ≤ (u + v) * (1 + b) := by nlinarith
  have heq : |u - v| * ((u + v) * (1 + b)) = |b ^ 2 * (3 - b) / 4| := by
    rw [← key, abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) huv), abs_of_pos h1]
    ring
  have hm : |u - v| * (3 / 8) ≤ |u - v| * ((u + v) * (1 + b)) :=
    mul_le_mul_of_nonneg_left hden (abs_nonneg _)
  nlinarith [sq_nonneg b, abs_nonneg (u - v)]

theorem inv_sqrt_le {b : ℝ} (hb : |b| ≤ 1 / 2) : 1 / Real.sqrt (1 + b) ≤ 2 := by
  have := inv_sqrt_lin hb
  have hb' := abs_le.mp hb
  rw [abs_le] at this
  nlinarith [sq_nonneg b, sq_abs b]

/-- **Product of two inverse square roots.** -/
theorem inv_sqrt_prod_lin {b c : ℝ} (hb : |b| ≤ 1 / 2) (hc : |c| ≤ 1 / 2) :
    |1 / Real.sqrt ((1 + b) * (1 + c)) - (1 - (b + c) / 2)| ≤ 8 * (b ^ 2 + c ^ 2) := by
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have e : 1 / Real.sqrt ((1 + b) * (1 + c)) =
      (1 / Real.sqrt (1 + b)) * (1 / Real.sqrt (1 + c)) := by
    rw [Real.sqrt_mul (by linarith)]; field_simp
  rw [e]
  set ub := 1 / Real.sqrt (1 + b)
  set uc := 1 / Real.sqrt (1 + c)
  have h1 := inv_sqrt_lin hb
  have h2 := inv_sqrt_lin hc
  have huc : 0 ≤ uc := by positivity
  have huc2 : uc ≤ 2 := inv_sqrt_le hc
  have split : ub * uc - (1 - (b + c) / 2) =
      (ub - (1 - b / 2)) * uc + (1 - b / 2) * (uc - (1 - c / 2)) + b * c / 4 := by ring
  rw [split]
  have t1 : |(ub - (1 - b / 2)) * uc| ≤ 3 * b ^ 2 * 2 := by
    rw [abs_mul, abs_of_nonneg huc]
    exact mul_le_mul h1 huc2 huc (by positivity)
  have t2 : |(1 - b / 2) * (uc - (1 - c / 2))| ≤ 2 * (3 * c ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) h2 (abs_nonneg _) (by norm_num)
  have t3 : |b * c / 4| ≤ (b ^ 2 + c ^ 2) / 8 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    nlinarith [sq_nonneg (|b| - |c|), sq_abs b, sq_abs c]
  calc _ ≤ |(ub - (1 - b / 2)) * uc| + |(1 - b / 2) * (uc - (1 - c / 2))| + |b * c / 4| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ 3 * b ^ 2 * 2 + 2 * (3 * c ^ 2) + (b ^ 2 + c ^ 2) / 8 := by linarith
    _ ≤ _ := by nlinarith [sq_nonneg b, sq_nonneg c]

/-- **Linearization of a normalized correlation entry.** -/
theorem corr_ratio_lin (ρ a b c : ℝ) (hb : |b| ≤ 1 / 2) (hc : |c| ≤ 1 / 2) :
    |(ρ + a) / Real.sqrt ((1 + b) * (1 + c)) - (ρ + a - ρ * (b + c) / 2)| ≤
      |a| * (|b| + |c|) / 2 + 8 * |ρ + a| * (b ^ 2 + c ^ 2) := by
  have h := inv_sqrt_prod_lin hb hc
  set P := 1 / Real.sqrt ((1 + b) * (1 + c))
  have e : (ρ + a) / Real.sqrt ((1 + b) * (1 + c)) = (ρ + a) * P := by simp only [P]; ring
  rw [e]
  have split : (ρ + a) * P - (ρ + a - ρ * (b + c) / 2) =
      -(a * (b + c) / 2) + (ρ + a) * (P - (1 - (b + c) / 2)) := by ring
  rw [split]
  calc _ ≤ |-(a * (b + c) / 2)| + |(ρ + a) * (P - (1 - (b + c) / 2))| := abs_add _ _
    _ ≤ |a| * (|b| + |c|) / 2 + |ρ + a| * (8 * (b ^ 2 + c ^ 2)) := by
        refine add_le_add ?_ ?_
        · rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_add _ _) (abs_nonneg _)) (by norm_num)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
