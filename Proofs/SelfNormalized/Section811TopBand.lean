/-
  §8.11, the lifted transform away from the low band.
  * `norm_cRow`: `|e^{U}| = e^{αw + γ(w²-1)}`;
  * `cRow_trivial`, `vector_trivial`: `‖E e^{ΣUᵢ}‖ ≤ Πᵢ Z(αᵢ) e^{|γᵢ|(B²+1)}` at every frequency;
  * `prod_tiltNorm_qf`: `Πᵢ Z(αᵢ) ≤ e^{qf(a)/2} exp(Σᵢ |αᵢ||γᵢ||μ₃| + 2/9 |αᵢ|³B³)`, which puts the
    real tilt of the sample transform on the same `e^{Q(a)/2}` scale as the Edgeworth transform;
  * `lift_transform_cRow`: the sample transform at `z = a - 2πiξ` as a product of complex rows.
-/
import SelfNormalized.Section811Band

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem norm_cRow (α β γ δ w : ℝ) :
    ‖cRow α β γ δ w‖ = Real.exp (α * w + γ * (w ^ 2 - 1)) := by
  unfold cRow
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]

theorem exp_quad_tilt_le {γ w : ℝ} (hw : |w| ≤ B) :
    Real.exp (γ * (w ^ 2 - 1)) ≤ Real.exp (|γ| * (B ^ 2 + 1)) := by
  apply Real.exp_le_exp.mpr
  have : |γ * (w ^ 2 - 1)| ≤ |γ| * (B ^ 2 + 1) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have : w ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg w) hw 2; rwa [sq_abs] at this
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
  exact (le_abs_self _).trans this

theorem cRow_trivial (weights : weightClass ν B) (α β γ δ : ℝ) :
    ‖∫ w, cRow α β γ δ w ∂(ν : Measure ℝ)‖ ≤
      tiltNorm ν α * Real.exp (|γ| * (B ^ 2 + 1)) := by
  unfold tiltNorm
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((exp_tilt_integrable weights α).mul_const _)
    ((weight_support weights).mono fun w hw => ?_)
  rw [norm_cRow, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_quad_tilt_le hw) (Real.exp_pos _).le

theorem vector_trivial (weights : weightClass ν B) {n : ℕ} (α β γ δ : Vec n) :
    ‖∫ w, ∏ i, cRow (α i) (β i) (γ i) (δ i) (w i) ∂sample ν n‖ ≤
      (∏ i, tiltNorm ν (α i)) * Real.exp ((∑ i, |γ i|) * (B ^ 2 + 1)) := by
  have hprod : ∫ w, ∏ i, cRow (α i) (β i) (γ i) (δ i) (w i) ∂sample ν n =
      ∏ i, ∫ y, cRow (α i) (β i) (γ i) (δ i) y ∂(ν : Measure ℝ) := by
    let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
    exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ)
      (fun i y => cRow (α i) (β i) (γ i) (δ i) y) ms
      (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))
  rw [hprod, norm_prod, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => cRow_trivial weights _ _ _ _

theorem prod_tiltNorm_qf (weights : weightClass ν B) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1) :
    ∏ i, tiltNorm ν (∑ j, a j * A j i) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        Real.exp (∑ i, (|∑ j, a j * A j i| * |∑ j, a j * R j i| * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
          2 / 9 * |∑ j, a j * A j i| ^ 3 * B ^ 3)) := by
  rw [← Real.exp_add, qf_liftCov, Finset.sum_div, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => (tiltNorm_pos ν _ weights).le) fun i _ => ?_
  refine (multiplier_row_mgf ν weights (hα i)).trans (Real.exp_le_exp.mpr ?_)
  have h4 : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 :=
    (sq_nonneg _).trans (lift_cov_nonneg weights)
  set p := ∑ j, a j * A j i
  set r := ∑ j, a j * R j i
  set m := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  have : -(p * r * m) ≤ |p| * |r| * |m| := by
    rw [← abs_mul, ← abs_mul]; exact neg_le_abs _
  nlinarith [mul_nonneg (sq_nonneg r) h4]

theorem lift_transform_cRow {k n : ℕ} (A R : Fin k → Vec n) (a ξ : Fin k → ℝ) :
    ∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (liftVec A R w j : ℂ)) ∂sample ν n =
      ∫ w, ∏ i, cRow (∑ j, a j * A j i) (∑ j, (-(2 * π * ξ j)) * A j i) (∑ j, a j * R j i)
        (∑ j, (-(2 * π * ξ j)) * R j i) (w i) ∂sample ν n := by
  rw [lift_transform_eq, ← vector_transform_cRow ν A R a (fun j => -(2 * π * ξ j))]
  congr 1; funext w; congr 1
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

end Section811
end OrdinaryWildThreeHalves
