/-
  §8.11, the covariance of the lifted vector and the modulus of the (W6) Gaussian part.
  For `Y_j = Σᵢ (A_ji wᵢ + R_ji (wᵢ² - 1))` put
    `C_jl = Σᵢ (A_ji A_li + μ₃ (A_ji R_li + R_ji A_li) + (μ₄ - 1) R_ji R_li)`.
  * `lift_quadratic`: `Σᵢ E Uᵢ² = Σ_{j,l} z_j z_l C_jl` for `sᵢ = Σ_j z_j A_ji`, `rᵢ = Σ_j z_j R_ji`;
  * `liftCov_psd`: `C` is positive semidefinite (from `μ₃² ≤ μ₄ - 1`);
  * `norm_gauss_part`: at `z = a + ib`, `‖Πᵢ e^{E Uᵢ²/2}‖ = exp((aᵀCa - bᵀCb)/2)`.
-/
import SelfNormalized.Section811SignedSmoothing

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The covariance matrix of the lifted vector. -/
def liftCov (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n) (j l : Fin k) : ℝ :=
  ∑ i, (A j i * A l i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (A j i * R l i + R j i * A l i) +
    ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (R j i * R l i))

def qf {k : ℕ} (C : Fin k → Fin k → ℝ) (x : Fin k → ℝ) : ℝ := ∑ j, ∑ l, x j * x l * C j l

theorem sq_expand {α : Type*} [CommRing α] {k : ℕ} (p r : Fin k → α) (m M : α) :
    (∑ j, p j) ^ 2 + 2 * (∑ j, p j) * (∑ j, r j) * m + (∑ j, r j) ^ 2 * M =
      ∑ j, ∑ l, (p j * p l + m * (p j * r l + r j * p l) + M * (r j * r l)) := by
  have h1 : ∀ f g : Fin k → α, (∑ j, f j) * (∑ l, g l) = ∑ j, ∑ l, f j * g l :=
    fun f g => Finset.sum_mul_sum _ _ _ _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← h1]
  simp only [← Finset.sum_mul]
  ring

theorem sum_swap3 {α : Type*} [AddCommMonoid α] {n k : ℕ} (g : Fin n → Fin k → Fin k → α) :
    ∑ i, ∑ j, ∑ l, g i j l = ∑ j, ∑ l, ∑ i, g i j l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem lift_quadratic (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ} (A R : Fin k → Vec n)
    (z : Fin k → ℂ) :
    ∑ i, ∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 2 ∂(ν : Measure ℝ) =
      ∑ j, ∑ l, z j * z l * (liftCov ν A R j l : ℂ) := by
  simp_rw [lifted_second_moment weights hB]
  have e : ∀ i, (∑ j, z j * A j i) ^ 2 + 2 * (∑ j, z j * A j i) * (∑ j, z j * R j i) *
      ((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) +
      (∑ j, z j * R j i) ^ 2 * (((∫ w, w ^ 4 ∂(ν : Measure ℝ) : ℝ) : ℂ) - 1) =
      ∑ j, ∑ l, z j * z l * ((A j i * A l i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
        (A j i * R l i + R j i * A l i) + ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
          (R j i * R l i) : ℝ) : ℂ) := fun i => by
    rw [sq_expand]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  calc ∑ i, ((∑ j, z j * A j i) ^ 2 +
        2 * (∑ j, z j * A j i) * (∑ j, z j * R j i) * ((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) +
        (∑ j, z j * R j i) ^ 2 * (((∫ w, w ^ 4 ∂(ν : Measure ℝ) : ℝ) : ℂ) - 1))
      = ∑ i, ∑ j, ∑ l, z j * z l * ((A j i * A l i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
        (A j i * R l i + R j i * A l i) + ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
          (R j i * R l i) : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ => e i
    _ = _ := by
        rw [sum_swap3]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        unfold liftCov
        rw [Complex.ofReal_sum, Finset.mul_sum]

theorem liftCov_symm {k n : ℕ} (A R : Fin k → Vec n) (j l : Fin k) :
    liftCov ν A R j l = liftCov ν A R l j := by
  unfold liftCov; refine Finset.sum_congr rfl fun i _ => by ring

theorem qf_liftCov {k n : ℕ} (A R : Fin k → Vec n) (x : Fin k → ℝ) :
    qf (liftCov ν A R) x = ∑ i, ((∑ j, x j * A j i) ^ 2 +
      2 * (∑ j, x j * A j i) * (∑ j, x j * R j i) * (∫ w, w ^ 3 ∂(ν : Measure ℝ)) +
      (∑ j, x j * R j i) ^ 2 * ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1)) := by
  simp_rw [sq_expand]
  rw [sum_swap3]
  unfold qf liftCov
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem liftCov_psd (weights : weightClass ν B) {k n : ℕ} (A R : Fin k → Vec n)
    (x : Fin k → ℝ) : 0 ≤ qf (liftCov ν A R) x := by
  rw [qf_liftCov]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := lift_cov_nonneg weights
  set p := ∑ j, x j * A j i
  set r := ∑ j, x j * R j i
  set m := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set M := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  nlinarith [sq_nonneg (p + r * m), mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)]

theorem re_qf {k : ℕ} (C : Fin k → Fin k → ℝ) (hC : ∀ j l, C j l = C l j) (a b : Fin k → ℝ) :
    (∑ j, ∑ l, ((a j : ℂ) + b j * I) * ((a l : ℂ) + b l * I) * (C j l : ℂ)).re =
      qf C a - qf C b := by
  unfold qf
  simp only [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem norm_gauss_part (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ} (A R : Fin k → Vec n)
    (a b : Fin k → ℝ) :
    ‖∏ i, Complex.exp ((∫ w, liftRow B (∑ j, ((a j : ℂ) + b j * I) * A j i)
        (∑ j, ((a j : ℂ) + b j * I) * R j i) w ^ 2 ∂(ν : Measure ℝ)) / 2)‖ =
      Real.exp ((qf (liftCov ν A R) a - qf (liftCov ν A R) b) / 2) := by
  rw [← Complex.exp_sum, Complex.norm_exp, ← Finset.sum_div,
    lift_quadratic weights hB A R, Complex.div_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, mul_zero, add_zero]
  rw [re_qf _ (liftCov_symm A R)]
  congr 1
  norm_num
  field_simp
  ring

end Section811
end OrdinaryWildThreeHalves
