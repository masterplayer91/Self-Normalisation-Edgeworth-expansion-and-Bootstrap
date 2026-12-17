/-
  §8.11, high-band envelopes and their Gaussian tails.
  * `euclid_norm_sq`, `abs_sum_mul_le`: `‖ξ‖² = Σ ξⱼ²`, `|Σ ξⱼ Mⱼ| ≤ ‖ξ‖ ρ` when `Σ Mⱼ² ≤ ρ²`;
  * `gauss_tail`: `∫_{‖ξ‖>r} e^{-c‖ξ‖²} ≤ e^{-cr²/2} (π/(c/2))^{k/2}`;
  * `cube_exp_le`: `(β₀ + β₁t)³/6 ≤ e^{β₀ + β₁²/(4c)} e^{ct²}`;
  * `edge_envelope`: with `λ|x|² ≤ qf(x)` and `bᵢ(ξ) ≤ β₀ + β₁‖ξ‖`,
    `‖T_edge(a - 2πiξ)‖ ≤ e^{qf(a)/2} (1 + n e^{β₀ + β₁²/(4π²λ)}) e^{-π²λ‖ξ‖²}`.
-/
import SelfNormalized.Section811ThreeBand

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem euclid_norm_sq {k : ℕ} (ξ : EuclideanSpace ℝ (Fin k)) : ‖ξ‖ ^ 2 = ∑ j, ξ j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

theorem abs_sum_mul_le {k : ℕ} (ξ : EuclideanSpace ℝ (Fin k)) (M : Fin k → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : ∑ j, M j ^ 2 ≤ ρ ^ 2) : |∑ j, ξ j * M j| ≤ ‖ξ‖ * ρ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, euclid_norm_sq]
  calc (∑ j, ξ j * M j) ^ 2 ≤ (∑ j, ξ j ^ 2) * ∑ j, M j ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ξ j) M
        simpa using this
    _ ≤ (∑ j, ξ j ^ 2) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hM (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem gauss_tail {k : ℕ} {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ, Real.exp (-(c * ‖ξ‖ ^ 2)) ≤
      Real.exp (-(c * r ^ 2 / 2)) * (π / (c / 2)) ^ ((k : ℝ) / 2) := by
  have hc2 : 0 < c / 2 := by positivity
  have i1 := (gauss_euclid_integrable (k := k) hc).integrableOn
    (s := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ)
  have i2 := ((gauss_euclid_integrable (k := k) hc2).const_mul
    (Real.exp (-(c * r ^ 2 / 2)))).integrableOn
    (s := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ)
  refine (setIntegral_mono_on i1 i2 measurableSet_closedBall.compl fun ξ hξ => ?_).trans ?_
  · have hr' : r < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : r ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hr hr'.le 2
    nlinarith
  · rw [integral_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← gauss_euclid_integral hc2]
    exact setIntegral_le_integral (gauss_euclid_integrable hc2)
      (ae_of_all _ fun ξ => (Real.exp_pos _).le)

theorem cube_exp_le {β₀ β₁ t c : ℝ} (h0 : 0 ≤ β₀) (h1 : 0 ≤ β₁) (ht : 0 ≤ t) (hc : 0 < c) :
    (β₀ + β₁ * t) ^ 3 / 6 ≤ Real.exp (β₀ + β₁ ^ 2 / (4 * c)) * Real.exp (c * t ^ 2) := by
  have e1 : (β₀ + β₁ * t) ^ 3 / 6 ≤ Real.exp (β₀ + β₁ * t) := by
    have := Real.pow_div_factorial_le_exp (x := β₀ + β₁ * t) (by positivity) 3
    simpa [Nat.factorial] using this
  refine e1.trans ?_
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have : β₁ * t ≤ β₁ ^ 2 / (4 * c) + c * t ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (β₁ - 2 * c * t)]
  linarith

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- **Edgeworth envelope** at all frequencies. -/
theorem edge_envelope (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) {lam β₀ β₁ : ℝ} (hlam : 0 < lam)
    (h0 : 0 ≤ β₀) (h1 : 0 ≤ β₁)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (ξ : EuclideanSpace ℝ (Fin k))
    (hlin : ∀ i, ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖) :
    ‖∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))) *
          Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))) := by
  refine (edge_transform_norm weights hB A R a ξ (fun _ => β₀ + β₁ * ‖ξ‖) hlin).trans ?_
  have hq := hqf (fun j => -(2 * π * ξ j))
  have hs : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
    rw [euclid_norm_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs] at hq
  have hc : 0 < π ^ 2 * lam := by positivity
  have hcube := cube_exp_le h0 h1 (norm_nonneg ξ) hc
  set K := Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))
  set q := qf (liftCov ν A R) (fun j => -(2 * π * ξ j))
  set t := ‖ξ‖
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : Real.exp ((qf (liftCov ν A R) a - q) / 2) ≤
      Real.exp (qf (liftCov ν A R) a / 2) * Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p1 : 1 + n * ((β₀ + β₁ * t) ^ 3 / 6) ≤ 1 + n * (K * Real.exp (π ^ 2 * lam * t ^ 2)) := by
    gcongr
  have p0 : 0 ≤ 1 + n * ((β₀ + β₁ * t) ^ 3 / 6) := by positivity
  calc Real.exp ((qf (liftCov ν A R) a - q) / 2) * (1 + n * ((β₀ + β₁ * t) ^ 3 / 6))
      ≤ Real.exp (qf (liftCov ν A R) a / 2) * Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) *
          (1 + n * (K * Real.exp (π ^ 2 * lam * t ^ 2))) :=
        mul_le_mul e1 p1 p0 (by positivity)
    _ ≤ Real.exp (qf (liftCov ν A R) a / 2) * ((1 + n * K) * Real.exp (-(π ^ 2 * lam * t ^ 2))) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have ea : Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) * Real.exp (π ^ 2 * lam * t ^ 2) =
            Real.exp (-(π ^ 2 * lam * t ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
        have eb : Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) ≤ Real.exp (-(π ^ 2 * lam * t ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        have : Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) * (1 + n * (K * Real.exp (π ^ 2 * lam * t ^ 2)))
            = Real.exp (-(2 * π ^ 2 * lam * t ^ 2)) + n * K * Real.exp (-(π ^ 2 * lam * t ^ 2)) := by
          rw [← ea]; ring
        rw [this]; nlinarith [Real.exp_pos (-(π ^ 2 * lam * t ^ 2)), Real.exp_pos (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))]

end Section811
end OrdinaryWildThreeHalves
