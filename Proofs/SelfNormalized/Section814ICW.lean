/-
  The weight-random second-order level shift `icw`: the inner correction at the lifted threshold is
  bounded by `√((h₀ + lin)² + 3 R₀ · IL)` on good weights. This keeps the second-order term of `E₁`
  at the mean of `(h₀ + lin)²` plus the inner width, with no maximum over the weights.
-/
import SelfNormalized.Section814InnerOfData

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- **The inner correction is within the inner width of its linearization.** -/
theorem ic_le_lin_IL (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1))
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (lam t : ℝ) (k : ℕ)
    (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH : ℝ)
    (hg : 0 < gt lam B₀ t) (w : Vec n) (hn : 0 < n) (hQ : ∀ j, 0 < Q0 x j j)
    (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| / gt lam B₀ t ≤
      |linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
          (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w| +
        (innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
          (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
            highTail ν d (resample x w) t (c (resample x w)) k) / gt lam B₀ t) := by
  have h1 := inner_lin_dG ν d x c lam t k B₀ (fun j l => ∑ a, A j a * A l a) κX κY
    (liftDelta ν (resample x w) A) κE κH (gt lam B₀ t) hg w (fun j l => rfl) hn hQ he
  have h2 := innerLinWd_leG ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
    (gt lam B₀ t) hg w
  rw [← abs_of_pos hg, ← abs_div, abs_of_pos hg]
  set a := innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t / gt lam B₀ t
  set b := linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
          (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w
  have : |a| ≤ |b| + |a - b| := by
    have := abs_add (a - b) b; rw [sub_add_cancel] at this; linarith
  linarith

/-- **Real step: a square bound for the weight-random shift.** -/
theorem ic_le_sqrt {ic b I IL R R₀ s t : ℝ} (hic0 : 0 ≤ ic) (hlin : ic ≤ |b| + I)
    (hR : |s - t| + ic ≤ R) (h2 : |s + b - t| ≤ R) (hI0 : 0 ≤ I) (hIL : I ≤ IL) (hRR : R ≤ R₀) :
    ic ≤ Real.sqrt (b ^ 2 + 3 * R₀ * IL) := by
  have hst := abs_nonneg (s - t)
  have hR0 : 0 ≤ R := by linarith
  have hb : |b| ≤ 2 * R := by
    have : |b| ≤ |s + b - t| + |s - t| := by
      have := abs_sub (s + b - t) (s - t)
      rw [show s + b - t - (s - t) = b by ring] at this; linarith
    linarith
  have icR : ic ≤ R := by linarith
  apply Real.le_sqrt_of_sq_le
  have e1 : ic ^ 2 ≤ ic * (|b| + I) := by rw [sq]; exact mul_le_mul_of_nonneg_left hlin hic0
  have e2 : ic * |b| ≤ (|b| + I) * |b| := mul_le_mul_of_nonneg_right hlin (abs_nonneg b)
  have e3 : ic * I ≤ R * I := mul_le_mul_of_nonneg_right icR hI0
  have e4 : I * |b| ≤ I * (2 * R) := mul_le_mul_of_nonneg_left hb hI0
  have e5 : 3 * R * I ≤ 3 * R₀ * IL := by
    have : R * I ≤ R₀ * IL := mul_le_mul hRR hIL hI0 (hR0.trans hRR)
    linarith
  have hb2 : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
  nlinarith

end Section811
end OrdinaryWildThreeHalves
