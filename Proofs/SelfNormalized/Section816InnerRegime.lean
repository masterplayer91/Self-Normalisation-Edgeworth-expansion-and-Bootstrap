/-
  A common cutoff for the multiplier concentration, W4 strip and two
  crossing estimates. The variance tolerance h is a parameter so that it
  can be decreased for the subsequent correlation comparison.
-/
import SelfNormalized.Section816InnerSample
import SelfNormalized.Section814Relaxed

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {B C D T₀ h q U s : ℝ}

/-- Here C√D bounds the positive levels and q/D bounds the leverage. -/
def innerCap (B C T₀ h : ℝ) : ℝ :=
  min (h ^ 2 / (4096 * (B ^ 2 + 1) ^ 2))
    (min (1 / (4 * B ^ 6))
      (min (T₀ ^ 2 / (16 * B ^ 2 * C ^ 2)) (1 / (64 * B ^ 2 * C ^ 2 * (B ^ 2 + 1)))))

theorem innerCap_pos (hB : 1 ≤ B) (hC : 1 ≤ C) (hT : 0 < T₀) (hh : 0 < h) :
    0 < innerCap B C T₀ h := by
  have : 0 < B := by linarith
  have : 0 < C := by linarith
  unfold innerCap
  positivity

theorem innerCap_properties (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hq : q ≤ innerCap B C T₀ h) :
    4096 * (B ^ 2 + 1) ^ 2 * q ≤ h ^ 2 ∧ 4 * B ^ 6 * q ≤ 1 ∧
    16 * B ^ 2 * C ^ 2 * q ≤ T₀ ^ 2 ∧ 64 * B ^ 2 * C ^ 2 * (B ^ 2 + 1) * q ≤ 1 := by
  have : 0 < B := by linarith
  have : 0 < C := by linarith
  simp only [innerCap, le_min_iff] at hq
  rcases hq with ⟨a, b, c, d⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp a
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp b
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp c
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp d

/-- Taking θ = √D and r = 10√D yields a tail of at most 6 exp(-8D) per pair. -/
theorem innerCap_concentration (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D) (hU : 0 < U)
    (hq : D * U ≤ innerCap B C T₀ h) :
    Real.sqrt D * Real.sqrt U * B ≤ 1 ∧
    4 * Real.exp (-(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (4 * U * 4))))) +
      2 * Real.exp (Real.sqrt D ^ 2 / 2 + Real.sqrt D ^ 3 * B ^ 3 * Real.sqrt U -
        Real.sqrt D * (10 * Real.sqrt D)) ≤ 6 * Real.exp (-(8 * D)) := by
  obtain ⟨hQ, hL, -⟩ := innerCap_properties hB hC hq
  have hD' : 0 < D := by linarith
  have hB' : 0 < B := by linarith
  have hl : Real.sqrt D * Real.sqrt U * B ^ 3 ≤ 1 / 2 := by
    have hs : (Real.sqrt D * Real.sqrt U * B ^ 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hD'.le, Real.sq_sqrt hU.le, ← pow_mul]
      norm_num
      nlinarith
    nlinarith
  constructor
  · have hb : B ≤ B ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hB (n := 2)) hB'.le]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Real.sqrt D * Real.sqrt U)).trans
      (hl.trans (by norm_num))
  · have h₁ : -(h ^ 2 / (4 * ((B ^ 2 + 1) ^ 2 * (4 * U * 4)))) ≤ -(8 * D) := by
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have hn : 0 ≤ (B ^ 2 + 1) ^ 2 * (D * U) := by positivity
      linarith
    have h₂ : Real.sqrt D ^ 2 / 2 + Real.sqrt D ^ 3 * B ^ 3 * Real.sqrt U -
        Real.sqrt D * (10 * Real.sqrt D) ≤ -(8 * D) := by
      rw [pow_succ (Real.sqrt D) 2, Real.sq_sqrt hD'.le]
      linarith [mul_le_mul_of_nonneg_left hl hD'.le, Real.sq_sqrt hD'.le]
    linarith [Real.exp_le_exp.mpr h₁, Real.exp_le_exp.mpr h₂]

theorem innerCap_levels (hB : 1 ≤ B) (hC : 1 ≤ C) (hT : 0 < T₀) (hD : 1 ≤ D)
    (hq : D * U ≤ innerCap B C T₀ h) {V : ℝ} (hV : 0 ≤ V)
    (hVU : V ≤ 16 * B ^ 2 * U) (hs : 0 < s) (hle : s ≤ C * Real.sqrt D) :
    V ≤ 1 / 4 ∧ s * Real.sqrt V ≤ T₀ ∧ s * Real.sqrt V * B ≤ 1 ∧
      2 * s ^ 2 * V * (B ^ 2 + 1) ≤ 1 / 2 := by
  obtain ⟨-, -, ht, hc⟩ := innerCap_properties hB hC hq
  have hD' : 0 < D := by linarith
  have hB' : 0 < B := by linarith
  have hC' : 0 < C := by linarith
  have hVD : C ^ 2 * D * V ≤ 16 * B ^ 2 * C ^ 2 * (D * U) := by
    linarith [mul_le_mul_of_nonneg_left hVU (by positivity : 0 ≤ C ^ 2 * D)]
  have hV1 : V ≤ C ^ 2 * D * V := le_mul_of_one_le_left hV
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hD)
  have hV2 : 16 * B ^ 2 * C ^ 2 * (D * U) * (B ^ 2 + 1) ≤ 1 / 4 := by linarith
  have hV3 := (mul_le_mul_of_nonneg_right hVD (by positivity : 0 ≤ B ^ 2 + 1)).trans hV2
  have hM4 : V ≤ 1 / 4 := hV1.trans ((le_mul_of_one_le_right (by positivity)
    (by nlinarith [sq_nonneg B] : 1 ≤ B ^ 2 + 1)).trans hV3)
  have hs2 := pow_le_pow_left₀ hs.le hle 2
  rw [mul_pow, Real.sq_sqrt hD'.le] at hs2
  have hV4 := mul_le_mul_of_nonneg_right hs2 hV
  have hV5 := (mul_le_mul_of_nonneg_right hV4 (by positivity : 0 ≤ B ^ 2 + 1)).trans hV3
  have he : (s * Real.sqrt V) ^ 2 = s ^ 2 * V := by rw [mul_pow, Real.sq_sqrt hV]
  refine ⟨hM4, ?_, ?_, by linarith⟩
  · have hu := hV4.trans (hVD.trans ht)
    nlinarith
  · have hu : (s * Real.sqrt V * B) ^ 2 ≤ 1 / 4 := by
      rw [mul_pow, he]
      nlinarith [show 0 ≤ s ^ 2 * V by positivity]
    nlinarith

theorem innerCap_linear_range {n : ℕ} (hD : 1 ≤ D) (hn : 400 * D ≤ (n : ℝ)) (hh : h ≤ 1 / 2) :
    10 * Real.sqrt D ≤ Real.sqrt n / 2 ∧ h / 2 + (10 * Real.sqrt D / Real.sqrt n) ^ 2 ≤ 1 / 2 := by
  have hD' : 0 ≤ D := by linarith
  have hn' : (0 : ℝ) < n := by linarith
  have he : (10 * Real.sqrt D) ^ 2 = 100 * D := by rw [mul_pow, Real.sq_sqrt hD']; ring
  constructor
  · nlinarith [Real.sq_sqrt hn'.le, Real.sqrt_nonneg (n : ℝ)]
  · rw [div_pow, he, Real.sq_sqrt hn'.le]
    have : 100 * D / n ≤ 1 / 4 := (div_le_iff₀ hn').mpr (by linarith)
    linarith

def innerCut (B C T₀ h : ℝ) : ℝ := Real.sqrt (innerCap B C T₀ h / 8)

theorem innerCut_pos (hB : 1 ≤ B) (hC : 1 ≤ C) (hT : 0 < T₀) (hh : 0 < h) :
    0 < innerCut B C T₀ h :=
  Real.sqrt_pos.mpr (div_pos (innerCap_pos hB hC hT hh) (by norm_num))

theorem innerCut_eq {n : ℕ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hT : 0 < T₀)
    (hh : 0 < h) (hn : 0 < n) (hD : 1 ≤ D) :
    D * (8 * (innerCut B C T₀ h * Real.sqrt n / Real.sqrt D) ^ 2 / n) = innerCap B C T₀ h := by
  have hD' : 0 < D := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := innerCap_pos hB hC hT hh
  rw [innerCut, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le, Real.sq_sqrt hD'.le]
  field_simp; ring

/-- The union bound over pairs is below six times the relaxed rate. -/
theorem innerCap_rate (n p : ℕ) [NeZero n] [NeZero p] :
    (p : ℝ) ^ 2 * (6 * Real.exp (-(8 * logSize n p))) ≤ 6 * DoubleWild.rateR n p := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hn' : (0 : ℝ) < n := by linarith
  have hp' : (0 : ℝ) < p := by linarith
  have he : Real.exp (-(8 * logSize n p)) ≤ 1 / (n * (p : ℝ) ^ 2) := by
    rw [one_div, ← Real.exp_log (show 0 < (n : ℝ) * p ^ 2 by positivity), ← Real.exp_neg,
      Real.exp_le_exp, Real.log_mul hn'.ne' (by positivity), Real.log_pow]
    unfold logSize
    norm_num
    linarith [Real.log_nonneg hn, Real.log_nonneg hp]
  calc
    _ ≤ (p : ℝ) ^ 2 * (6 * (1 / (n * (p : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _)
    _ = 6 * (1 / (n : ℝ)) := by field_simp; ring
    _ ≤ 6 * DoubleWild.rate2 n p :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (one_le_pow₀ (logSize_ge_one n p)) hn'.le) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (DoubleWild.rate2_le_rateR n p) (by norm_num)

end Section811
end OrdinaryWildThreeHalves
