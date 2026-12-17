/-
  Second-order linearization of a sample correlation around the population (outer level W3,
  Hessian part). For moments `u` (cross), `p`, `q` (variances) near `(R, 1, 1)`:
  `u/√(pq) = R + (u - R) - R((p - 1) + (q - 1))/2 + O(δ²)`.
-/
import SelfNormalized.Section814CorrData

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- `1/√s - 1 + (s-1)/2 = (s-1)² (r+2)/(2r(r+1)²)`, `r = √s`. -/
theorem inv_sqrt_taylor {s : ℝ} (hs : 1 / 4 ≤ s) :
    |1 / Real.sqrt s - 1 + (s - 1) / 2| ≤ 5 / 2 * (s - 1) ^ 2 := by
  have hs0 : 0 < s := by linarith
  set r := Real.sqrt s with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs0
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0.le
  have hr12 : 1 / 2 ≤ r := by
    have h := Real.sqrt_le_sqrt hs
    have e : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e] at h; exact h
  show |1 / r - 1 + (s - 1) / 2| ≤ 5 / 2 * (s - 1) ^ 2
  have e : 1 / r - 1 + (s - 1) / 2 = (r - 1) ^ 2 * (r + 2) / (2 * r) := by
    rw [← hr2]; field_simp; ring
  have e2 : (s - 1) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by rw [← hr2]; ring
  rw [e, e2, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  have h2 : r + 2 ≤ 5 / 2 * (r + 1) ^ 2 * (2 * r) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-- **Second-order correlation linearization.** -/
theorem corr_lin2 {u p q R δ : ℝ} (hR : |R| ≤ 1) (hu : |u - R| ≤ δ) (hp : |p - 1| ≤ δ)
    (hq : |q - 1| ≤ δ) (hδ : δ ≤ 1 / 4) :
    |u / Real.sqrt (p * q) - R - ((u - R) - R * ((p - 1) + (q - 1)) / 2)| ≤ 32 * δ ^ 2 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hu
  have hp' := abs_le.1 hp
  have hq' := abs_le.1 hq
  set s := p * q
  have hs1 : |s - 1| ≤ 3 * δ := by
    have e : s - 1 = (p - 1) + (q - 1) + (p - 1) * (q - 1) := by simp only [s]; ring
    rw [e]
    have : |(p - 1) * (q - 1)| ≤ δ := by
      rw [abs_mul]; nlinarith [abs_nonneg (p - 1), abs_nonneg (q - 1)]
    have := abs_add ((p - 1) + (q - 1)) ((p - 1) * (q - 1))
    have := abs_add (p - 1) (q - 1)
    linarith
  have hs4 : 1 / 4 ≤ s := by have := (abs_le.1 hs1).1; linarith
  have hT := inv_sqrt_taylor hs4
  set r := 1 / Real.sqrt s
  have hr : |r - 1| ≤ 8 * δ := by
    have : |r - 1| ≤ |r - 1 + (s - 1) / 2| + |s - 1| / 2 := by
      have := abs_sub (r - 1 + (s - 1) / 2) ((s - 1) / 2)
      rw [show r - 1 + (s - 1) / 2 - (s - 1) / 2 = r - 1 by ring, abs_div,
        abs_of_pos (by norm_num : (0:ℝ) < 2)] at this
      exact this
    have hsq : (s - 1) ^ 2 ≤ 9 * δ ^ 2 := by
      have := sq_le_sq' (abs_le.1 hs1).1 (abs_le.1 hs1).2; nlinarith
    nlinarith
  have hpq : |(s - 1) - ((p - 1) + (q - 1))| ≤ δ ^ 2 := by
    rw [show (s - 1) - ((p - 1) + (q - 1)) = (p - 1) * (q - 1) by simp only [s]; ring, abs_mul]
    nlinarith [abs_nonneg (p - 1), abs_nonneg (q - 1)]
  have e : u / Real.sqrt s - R - ((u - R) - R * ((p - 1) + (q - 1)) / 2) =
      (u - R) * (r - 1) + R * (r - 1 + (s - 1) / 2) - R * ((s - 1) - ((p - 1) + (q - 1))) / 2 := by
    simp only [r]; ring
  rw [e]
  have t1 : |(u - R) * (r - 1)| ≤ 8 * δ ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (u - R), abs_nonneg (r - 1)]
  have hsq : (s - 1) ^ 2 ≤ 9 * δ ^ 2 := by
    have := sq_le_sq' (abs_le.1 hs1).1 (abs_le.1 hs1).2; nlinarith
  have t2 : |R * (r - 1 + (s - 1) / 2)| ≤ 5 / 2 * (9 * δ ^ 2) := by
    rw [abs_mul]; nlinarith [abs_nonneg R, abs_nonneg (r - 1 + (s - 1) / 2)]
  have t3 : |R * ((s - 1) - ((p - 1) + (q - 1))) / 2| ≤ δ ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul hR hpq (abs_nonneg _) (by norm_num)
    linarith
  have := abs_add ((u - R) * (r - 1)) (R * (r - 1 + (s - 1) / 2))
  have := abs_sub ((u - R) * (r - 1) + R * (r - 1 + (s - 1) / 2))
    (R * ((s - 1) - ((p - 1) + (q - 1))) / 2)
  nlinarith

end Section811
end OrdinaryWildThreeHalves
