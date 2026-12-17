/-
  Size of the band error `bandErrorUP_d` in terms of a few scalar summaries: `Σ bᵢ³ ≤ s₃`,
  `Σ bᵢ⁴ ≤ s₄` (rows small, `bᵢ ≤ 1/4`) and the tilt-excess exponents `τ₁, τ₂`.
-/
import SelfNormalized.Section814LiftRel

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem exp_sub_one_le_mul_exp {x : ℝ} (hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hp := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith

theorem quartic_row_le {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1 / 4) :
    (b ^ 3 / 6 + b ^ 4) ^ 2 + b ^ 4 ≤ 2 * b ^ 4 := by
  have hb3 : b ^ 3 / 6 + b ^ 4 ≤ b ^ 2 := by
    have : b ^ 3 ≤ b ^ 2 := by nlinarith [pow_nonneg h0 2]
    have : b ^ 4 ≤ b ^ 3 := by nlinarith [pow_nonneg h0 3]
    nlinarith [pow_nonneg h0 2]
  have hnn : 0 ≤ b ^ 3 / 6 + b ^ 4 := by positivity
  have : (b ^ 3 / 6 + b ^ 4) ^ 2 ≤ (b ^ 2) ^ 2 := pow_le_pow_left₀ hnn hb3 2
  nlinarith

variable {ν : ProbabilityMeasure ℝ}

/-- **Explicit size of the band error.** -/
theorem bandErrorUP_le (ν : ProbabilityMeasure ℝ) (d : ℕ) {θ : ℝ} (hθ : 1 ≤ θ) (B c u₁ : ℝ)
    (hc : 0 ≤ c) {k n : ℕ} (v : ℝ≥0) (s r g lam P β₀ β₁ : ℝ) (hg : 0 < c * g) (hlam : 0 < lam)
    (ρAi ρRi b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 1 / 4) {s₃ s₄ τ₁ τ₂ : ℝ}
    (h3 : ∑ i, b i ^ 3 ≤ s₃) (h4 : ∑ i, b i ^ 4 ≤ s₄)
    (hτ₁ : ∑ i, (s * ρAi i * (s * ρRi i) * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
        2 / 9 * (s * ρAi i) ^ 3 * B ^ 3) ≤ τ₁)
    (hτ₂ : ∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1) ≤ τ₂) :
    bandErrorUP_d ν d θ B c u₁ (k := k) v s r g lam P β₀ β₁ ρAi ρRi b ≤
      (2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) + Real.exp (θ * s₃ / 6) / θ ^ (d + 1)) *
          (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
        (Real.exp τ₁ * Real.exp (τ₂ * Real.exp (c * u₁ ^ 2))) *
          (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
            Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
        (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
          (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2)) := by
  unfold bandErrorUP_d
  have hs3 : ∑ i, b i ^ 3 / 6 ≤ s₃ / 6 := by rw [← sum_div]; linarith
  have hq : ∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4) ≤ 2 * s₄ := by
    calc _ ≤ ∑ i, 2 * b i ^ 4 := sum_le_sum fun i _ => quartic_row_le (hb0 i) (hb i)
      _ = 2 * ∑ i, b i ^ 4 := by rw [mul_sum]
      _ ≤ _ := by linarith
  have hq0 : 0 ≤ ∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4) := by
    apply sum_nonneg; intro i _; positivity
  have hs40 : 0 ≤ s₄ := le_trans (sum_nonneg fun i _ => by have := hb0 i; positivity) h4
  have T1a : Real.exp (∑ i, b i ^ 3 / 6) *
      (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) ≤
      2 * s₄ * Real.exp (s₃ / 6 + 2 * s₄) := by
    have e1 := exp_sub_one_le_mul_exp hq0
    have e2 : Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1 ≤
        2 * s₄ * Real.exp (2 * s₄) :=
      e1.trans (mul_le_mul hq (Real.exp_le_exp.mpr hq) (Real.exp_pos _).le (by linarith))
    have e3 : 0 ≤ Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1 := by
      have := Real.one_le_exp hq0; linarith
    calc _ ≤ Real.exp (s₃ / 6) * (2 * s₄ * Real.exp (2 * s₄)) :=
          mul_le_mul (Real.exp_le_exp.mpr hs3) e2 e3 (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  have hθ0 : 0 < θ := by linarith
  have T1b : Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1) ≤ Real.exp (θ * s₃ / 6) / θ ^ (d + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hs3 hθ0.le
    linarith
  have hk1 : 0 ≤ (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have T1 := mul_le_mul_of_nonneg_right (add_le_add T1a T1b) hk1
  have hk2 : 0 ≤ Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
      Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) := by
    have : 0 ≤ (π / (c * g / 2)) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (π / (2 * π ^ 2 * (v : ℝ))) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (by have := v.2; positivity) _
    positivity
  have hE : 0 ≤ Real.exp (c * u₁ ^ 2) := (Real.exp_pos _).le
  have T2a : Real.exp (∑ i, (s * ρAi i * (s * ρRi i) * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
        2 / 9 * (s * ρAi i) ^ 3 * B ^ 3)) *
      Real.exp ((∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)) ≤
      Real.exp τ₁ * Real.exp (τ₂ * Real.exp (c * u₁ ^ 2)) :=
    mul_le_mul (Real.exp_le_exp.mpr hτ₁)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ₂ hE)) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have T2 := mul_le_mul_of_nonneg_right T2a hk2
  linarith

/-! ### Row sizes of standardized lift columns -/

section RowSizes

variable {k n : ℕ} (A R : Fin k → Vec n)

/-- Row norms of the lift coefficients. -/
def rowNA (i : Fin n) : ℝ := Real.sqrt (∑ j, A j i ^ 2)

theorem rowNA_sq (i : Fin n) : rowNA A i ^ 2 = ∑ j, A j i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)

theorem rowNA_nonneg (i : Fin n) : 0 ≤ rowNA A i := Real.sqrt_nonneg _

theorem rowNR_le {σ : ℝ} (hσ : 0 ≤ σ) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2) (i : Fin n) :
    rowNA R i ≤ σ / 2 * rowNA A i ^ 2 := by
  rw [rowNA_sq]
  unfold rowNA
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc ∑ j, R j i ^ 2 ≤ ∑ j, (σ / 2) ^ 2 * (A j i ^ 2) ^ 2 := sum_le_sum fun j _ => by
        rw [← sq_abs (R j i), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR j i) 2
    _ = (σ / 2) ^ 2 * ∑ j, (A j i ^ 2) ^ 2 := by rw [mul_sum]
    _ ≤ (σ / 2) ^ 2 * (∑ j, A j i ^ 2) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_sq_le_sq_sum_of_nonneg fun j _ => sq_nonneg _
    _ = _ := by ring

theorem sum_rowNA_sq (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) : ∑ i, rowNA A i ^ 2 = k := by
  simp_rw [rowNA_sq]
  rw [sum_comm]; simp [hA1]

theorem rowNA_sq_le {M₁ : ℝ} (hM : ∀ j i, A j i ^ 2 ≤ M₁) (i : Fin n) : rowNA A i ^ 2 ≤ k * M₁ := by
  rw [rowNA_sq]
  calc ∑ j, A j i ^ 2 ≤ ∑ _j : Fin k, M₁ := sum_le_sum fun j _ => hM j i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_rowNA_four {m₄ : ℝ} (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) :
    ∑ i, rowNA A i ^ 4 ≤ (k : ℝ) ^ 2 * m₄ := by
  have e : ∀ i, rowNA A i ^ 4 = (∑ j, A j i ^ 2) ^ 2 := fun i => by
    rw [show rowNA A i ^ 4 = (rowNA A i ^ 2) ^ 2 by ring, rowNA_sq]
  simp_rw [e]
  calc ∑ i, (∑ j, A j i ^ 2) ^ 2 ≤ ∑ i, (k : ℝ) * ∑ j, (A j i ^ 2) ^ 2 := sum_le_sum fun i _ => by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun j => A j i ^ 2)
        simpa using this
    _ = (k : ℝ) * ∑ j, ∑ i, A j i ^ 4 := by
        rw [← mul_sum, sum_comm]; congr 1
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ (k : ℝ) * ∑ _j : Fin k, m₄ := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h4 j) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem sum_rowNA_cube (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1) {m₄ : ℝ} (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) :
    ∑ i, rowNA A i ^ 3 ≤ Real.sqrt ((k : ℝ) ^ 3 * m₄) := by
  apply Real.le_sqrt_of_sq_le
  have key := sum_mul_sq_le_sq_mul_sq univ (fun i => rowNA A i) (fun i => rowNA A i ^ 2)
  have e1 : ∑ i, rowNA A i ^ 3 = ∑ i, rowNA A i * rowNA A i ^ 2 :=
    sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (rowNA A i ^ 2) ^ 2 = ∑ i, rowNA A i ^ 4 := sum_congr rfl fun i _ => by ring
  rw [e1]
  refine key.trans ?_
  rw [e2, sum_rowNA_sq A hA1]
  calc (k : ℝ) * ∑ i, rowNA A i ^ 4 ≤ k * ((k : ℝ) ^ 2 * m₄) :=
        mul_le_mul_of_nonneg_left (sum_rowNA_four A h4) (by positivity)
    _ = _ := by ring

/-- **Row-size summaries of standardized lift columns.** -/
theorem lift_sizes {σ M₁ m₄ S r B m3 : ℝ} (hσ : 0 ≤ σ) (hM₁ : 0 ≤ M₁) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (hB : 0 ≤ B) (hR : ∀ j i, |R j i| ≤ σ / 2 * A j i ^ 2) (hA1 : ∀ j, ∑ i, A j i ^ 2 = 1)
    (hM : ∀ j i, A j i ^ 2 ≤ M₁) (h4 : ∀ j, ∑ i, A j i ^ 4 ≤ m₄) :
    let Kb := (S + 2 * π * r) * (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1))
    let b := fun i => (S + 2 * π * r) * (rowNA A i * B + rowNA R i * (B ^ 2 + 1))
    (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ Kb * Real.sqrt (k * M₁)) ∧
    ∑ i, b i ^ 3 ≤ Kb ^ 3 * Real.sqrt ((k : ℝ) ^ 3 * m₄) ∧
    ∑ i, b i ^ 4 ≤ Kb ^ 4 * ((k : ℝ) ^ 2 * m₄) ∧
    ∑ i, (S * rowNA A i * (S * rowNA R i) * |m3| + 2 / 9 * (S * rowNA A i) ^ 3 * B ^ 3) ≤
      (S ^ 2 * |m3| * (σ / 2) + 2 / 9 * S ^ 3 * B ^ 3) * Real.sqrt ((k : ℝ) ^ 3 * m₄) ∧
    ∑ i, (Real.exp (S * rowNA R i * (B ^ 2 + 1)) - 1) ≤
      S * (σ / 2) * (B ^ 2 + 1) * k * Real.exp (S * (σ / 2) * (B ^ 2 + 1) * (k * M₁)) := by
  intro Kb b
  have hA0 := rowNA_nonneg A
  have hR0 := rowNA_nonneg R
  have hRle := rowNR_le A R hσ hR
  have hAle : ∀ i, rowNA A i ≤ Real.sqrt (k * M₁) := fun i =>
    Real.le_sqrt_of_sq_le (rowNA_sq_le A hM i)
  have hsq0 : 0 ≤ Real.sqrt (k * M₁) := Real.sqrt_nonneg _
  have hSr : 0 ≤ S + 2 * π * r := by positivity
  have hKb0 : 0 ≤ Kb := by positivity
  have hb0 : ∀ i, 0 ≤ b i := fun i => by have := hA0 i; have := hR0 i; positivity
  have hbK : ∀ i, b i ≤ Kb * rowNA A i := fun i => by
    have h1 : rowNA R i ≤ σ / 2 * Real.sqrt (k * M₁) * rowNA A i := by
      refine (hRle i).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAle i) (by positivity)) (hA0 i)
    have h2 : rowNA A i * B + rowNA R i * (B ^ 2 + 1) ≤
        (B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1)) * rowNA A i := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ B ^ 2 + 1)
      nlinarith
    calc b i = (S + 2 * π * r) * (rowNA A i * B + rowNA R i * (B ^ 2 + 1)) := rfl
      _ ≤ (S + 2 * π * r) * ((B + σ / 2 * Real.sqrt (k * M₁) * (B ^ 2 + 1)) * rowNA A i) :=
          mul_le_mul_of_nonneg_left h2 hSr
      _ = Kb * rowNA A i := by simp only [Kb]; ring
  refine ⟨hb0, fun i => (hbK i).trans (mul_le_mul_of_nonneg_left (hAle i) hKb0), ?_, ?_, ?_, ?_⟩
  · calc ∑ i, b i ^ 3 ≤ ∑ i, Kb ^ 3 * rowNA A i ^ 3 := sum_le_sum fun i _ => by
          rw [← mul_pow]; exact pow_le_pow_left₀ (hb0 i) (hbK i) 3
      _ = Kb ^ 3 * ∑ i, rowNA A i ^ 3 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rowNA_cube A hA1 h4) (by positivity)
  · calc ∑ i, b i ^ 4 ≤ ∑ i, Kb ^ 4 * rowNA A i ^ 4 := sum_le_sum fun i _ => by
          rw [← mul_pow]; exact pow_le_pow_left₀ (hb0 i) (hbK i) 4
      _ = Kb ^ 4 * ∑ i, rowNA A i ^ 4 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rowNA_four A h4) (by positivity)
  · calc _ ≤ ∑ i, (S ^ 2 * |m3| * (σ / 2) + 2 / 9 * S ^ 3 * B ^ 3) * rowNA A i ^ 3 :=
          sum_le_sum fun i _ => by
            have h1 : S * rowNA A i * (S * rowNA R i) * |m3| ≤
                S ^ 2 * |m3| * (σ / 2) * rowNA A i ^ 3 := by
              have := mul_le_mul_of_nonneg_left (hRle i)
                (by have := hA0 i; positivity : (0:ℝ) ≤ S ^ 2 * |m3| * rowNA A i)
              nlinarith
            have h2 : 2 / 9 * (S * rowNA A i) ^ 3 * B ^ 3 = 2 / 9 * S ^ 3 * B ^ 3 * rowNA A i ^ 3 := by
              ring
            rw [h2]; nlinarith
      _ = (S ^ 2 * |m3| * (σ / 2) + 2 / 9 * S ^ 3 * B ^ 3) * ∑ i, rowNA A i ^ 3 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rowNA_cube A hA1 h4) (by positivity)
  · set X := S * (σ / 2) * (B ^ 2 + 1) * (k * M₁)
    have hx : ∀ i, S * rowNA R i * (B ^ 2 + 1) ≤ S * (σ / 2) * (B ^ 2 + 1) * rowNA A i ^ 2 := fun i => by
      have := mul_le_mul_of_nonneg_left (hRle i) (by positivity : (0:ℝ) ≤ S * (B ^ 2 + 1))
      nlinarith
    have hxX : ∀ i, S * rowNA R i * (B ^ 2 + 1) ≤ X := fun i =>
      (hx i).trans (mul_le_mul_of_nonneg_left (rowNA_sq_le A hM i) (by positivity))
    calc _ ≤ ∑ i, (S * (σ / 2) * (B ^ 2 + 1) * rowNA A i ^ 2) * Real.exp X :=
          sum_le_sum fun i _ => by
            have hx0 : 0 ≤ S * rowNA R i * (B ^ 2 + 1) := by have := hR0 i; positivity
            refine (exp_sub_one_le_mul_exp hx0).trans ?_
            exact mul_le_mul (hx i) (Real.exp_le_exp.mpr (hxX i)) (Real.exp_pos _).le
              (by have := hA0 i; positivity)
      _ = S * (σ / 2) * (B ^ 2 + 1) * (∑ i, rowNA A i ^ 2) * Real.exp X := by
          rw [← sum_mul, ← mul_sum]
      _ = _ := by rw [sum_rowNA_sq A hA1]

end RowSizes

end Section811
end OrdinaryWildThreeHalves
