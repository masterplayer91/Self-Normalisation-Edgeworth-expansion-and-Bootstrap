/-
  The scalar regime for the lift error: with `r_K = √(ρ₀ + ρ₁K²)` and conditions stated once at
  the maximal size `k+1`, the band-error bound `relXBound` at every size `K ≤ k+1` is at most
  `E·C^K` with `E = 2e³·720·W⁴B₁⁴m₄ + e/θ^{d+1} + 3ε` (polynomial factors in `K` are absorbed
  into `C^K` via `K⁶ ≤ 720 e^K`).
-/
import SelfNormalized.Section814LiftUniform

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem pow_le_fact_exp (K : ℕ) (m : ℕ) : (K : ℝ) ^ m ≤ (m.factorial : ℝ) * Real.exp K := by
  have h := Real.pow_div_factorial_le_exp (K : ℝ) (Nat.cast_nonneg K) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf] at h; linarith

theorem sqrt_le_self_nat {K : ℕ} (hK : 1 ≤ K) : Real.sqrt K ≤ K := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- The tilt scale grows at most linearly in `K`. -/
theorem liftScale_le {lam v h l₀ : ℝ} (hl₀ : 0 < l₀) (hlam : l₀ ≤ lam) (hv : 0 ≤ v) {K : ℕ}
    (hK : 1 ≤ K) : liftScale lam v h K ≤ K * Real.sqrt (2 * (h ^ 2 / l₀ ^ 2 + 1)) := by
  unfold liftScale
  have hl : 0 < lam + v := by linarith
  have e1 : (lam + v)⁻¹ / (lam + v) ≤ 1 / l₀ ^ 2 := by
    have : (lam + v)⁻¹ / (lam + v) = 1 / (lam + v) ^ 2 := by field_simp; ring
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl₀.le (by linarith) 2)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e2 : 2 * (((lam + v)⁻¹ / (lam + v)) * ((K : ℝ) * h ^ 2) + (K : ℝ)) ≤
      (K : ℝ) * (2 * (h ^ 2 / l₀ ^ 2 + 1)) := by
    have := mul_le_mul_of_nonneg_right e1 (by positivity : (0:ℝ) ≤ K * h ^ 2)
    have e3 : 1 / l₀ ^ 2 * (K * h ^ 2) = K * (h ^ 2 / l₀ ^ 2) := by ring
    nlinarith
  calc Real.sqrt (2 * (((lam + v)⁻¹ / (lam + v)) * ((K : ℝ) * h ^ 2) + (K : ℝ)))
      ≤ Real.sqrt ((K : ℝ) * (2 * (h ^ 2 / l₀ ^ 2 + 1))) := Real.sqrt_le_sqrt e2
    _ = Real.sqrt K * Real.sqrt (2 * (h ^ 2 / l₀ ^ 2 + 1)) := Real.sqrt_mul hK0 _
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_self_nat hK) (Real.sqrt_nonneg _)

theorem rpow_half_eq (x : ℝ) (hx : 0 ≤ x) (K : ℕ) : x ^ ((K : ℝ) / 2) = Real.sqrt x ^ K := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

theorem rpow_half_le (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (K : ℕ) :
    x ^ ((K : ℝ) / 2) ≤ (1 + Real.sqrt y) ^ K := by
  rw [rpow_half_eq x hx]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt hxy).trans (by linarith [Real.sqrt_nonneg y])) K

/-- The regime radius `r_K = √(ρ₀ + ρ₁ K²)`. -/
def regR (ρ₀ ρ₁ : ℝ) (K : ℕ) : ℝ := Real.sqrt (ρ₀ + ρ₁ * (K : ℝ) ^ 2)

theorem regR_sq {ρ₀ ρ₁ : ℝ} (h0 : 0 ≤ ρ₀) (h1 : 0 ≤ ρ₁) (K : ℕ) :
    regR ρ₀ ρ₁ K ^ 2 = ρ₀ + ρ₁ * (K : ℝ) ^ 2 := Real.sq_sqrt (by positivity)

theorem regR_le {ρ₀ ρ₁ : ℝ} (h0 : 0 ≤ ρ₀) (h1 : 0 ≤ ρ₁) {K : ℕ} (hK : 1 ≤ K) :
    regR ρ₀ ρ₁ K ≤ K * Real.sqrt (ρ₀ + ρ₁) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold regR
  rw [show (K : ℝ) * Real.sqrt (ρ₀ + ρ₁) = Real.sqrt ((K : ℝ) ^ 2 * (ρ₀ + ρ₁)) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have h2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right h2 h0
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The lift regime.** Conditions at the maximal size `N = k+1` give, at every size `K ≤ N`,
the smallness conditions and `relXBound ≤ E·C^K`. -/
theorem lift_regime (ν : ProbabilityMeasure ℝ) (d : ℕ) (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ)
    {B c u₁ T : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (n : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ)) {gA : ℝ}
    (hcg : 0 < c * (2 * π ^ 2 * gA)) (s : ℝ) {M₁ m₄ : ℝ} (hM₁ : 0 ≤ M₁) (hm₄ : 0 < m₄)
    (lam : ℕ → ℝ) {l₀ : ℝ} (hl₀ : 0 < l₀) (N : ℕ) (hN : 1 ≤ N)
    (hlam : ∀ K, 1 ≤ K → K ≤ N → l₀ ≤ lam K) {ρ₀ ρ₁ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁)
    (hε : 0 < ε) :
    let S₁ := Real.sqrt (2 * (|s| ^ 2 / l₀ ^ 2 + 1))
    let W := S₁ + 2 * π * Real.sqrt (ρ₀ + ρ₁)
    let B₁ := B + (B ^ 2 + 1) / 2
    let cg := c * (2 * π ^ 2 * gA)
    let m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
    |s| * Real.sqrt (N * M₁) ≤ 1 → Real.sqrt (N * M₁) ≤ 1 →
    θ * ((N : ℝ) ^ 5 * (W * B₁) ^ 3 * Real.sqrt m₄) ≤ 3 →
    (N : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ ≤ 1 / 2 →
    (N : ℝ) ^ 2 * S₁ * |s| * (B ^ 2 + 1) * M₁ / 2 ≤ 1 →
    4 * ((N : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) * Real.sqrt m₄ +
      S₁ * |s| * (B ^ 2 + 1) * Real.exp (1 + c * u₁ ^ 2) / 2) ≤ ρ₁ * cg →
    Real.exp (-(cg * ρ₀ / 4)) ≤ ε →
    cg * (ρ₀ + ρ₁ * (N : ℝ) ^ 2) / 4 + N * |Real.log (π / (2 * π ^ 2 * v))| / 2 + Real.log (1 / ε) ≤
      c * (u₁ ^ 2 * gA ^ 2 / (4 * ((N : ℝ) ^ 2 * m₄))) →
    1 + d * Real.log (1 + n * Real.exp (2 + B₁ ^ 2 * d / l₀)) + Real.log (1 / ε) ≤
      π ^ 2 * l₀ * ρ₀ / 2 →
    N * S₁ * Real.sqrt (N * M₁) ≤ T → N * S₁ * Real.sqrt (N * M₁) * B ≤ 1 →
    N * W * B₁ * Real.sqrt (N * M₁) ≤ 1 / 4 →
    ∀ K, 1 ≤ K → K ≤ N →
      smallOK B T (lam K) v |s| |s| M₁ m₄ (regR ρ₀ ρ₁ K) K ∧
      relXBound ν d θ B c u₁ n v (lam K) gA (regR ρ₀ ρ₁ K) |s| M₁ m₄ |s| K ≤
        (2 * Real.exp 3 * 720 * (W * B₁) ^ 4 * m₄ + Real.exp 1 / θ ^ (d + 1) + 3 * ε) *
          (Real.exp 1 * (1 + Real.sqrt (π / (2 * π ^ 2 * l₀))) * (1 + Real.sqrt (π / (cg / 2))) *
            (1 + Real.sqrt (π / (π ^ 2 * l₀ / 2)))) ^ K := by
  intro S₁ W B₁ cg m3 H1 H1' H2 H3 H4 H5 H6 H7 H8 HT HsB HKb K hK1 hKN
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKNr : (K : ℝ) ≤ N := by exact_mod_cast hKN
  have hK0 : (0 : ℝ) ≤ K := by linarith only [hKr]
  have hl := hlam K hK1 hKN
  have hlpos : 0 < lam K := by linarith only [hl, hl₀]
  have hS₁ : 0 ≤ S₁ := Real.sqrt_nonneg _
  have hW : 0 ≤ W := by positivity
  have hB₁ : 0 ≤ B₁ := by positivity
  set S := liftScale (lam K) v |s| K with hSdef
  set r := regR ρ₀ ρ₁ K with hrdef
  have hS : S ≤ K * S₁ := liftScale_le hl₀ hl (NNReal.coe_nonneg v) hK1
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hr : r ≤ K * Real.sqrt (ρ₀ + ρ₁) := regR_le hρ₀ hρ₁ hK1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ρ₀ + ρ₁ * (K : ℝ) ^ 2 := regR_sq hρ₀ hρ₁ K
  have hSr : S + 2 * π * r ≤ K * W := by
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 2 * π)
    have e : (K : ℝ) * W = K * S₁ + 2 * π * (K * Real.sqrt (ρ₀ + ρ₁)) := by simp only [W]; ring
    rw [e]; linarith only [hS, h2]
  have hsq : Real.sqrt (K * M₁) ≤ Real.sqrt (N * M₁) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hKNr hM₁)
  have hsq0 : 0 ≤ Real.sqrt (K * M₁) := Real.sqrt_nonneg _
  have hsK1 : |s| * Real.sqrt (K * M₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq (abs_nonneg s)).trans H1
  have hB' : B + |s| / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1) ≤ B₁ := by
    have e : |s| / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1) = (|s| * Real.sqrt (K * M₁)) * ((B ^ 2 + 1) / 2) := by
      ring
    have h := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ (B ^ 2 + 1) / 2) hsK1
    simp only [B₁]; rw [e]; linarith only [h]
  have hB'0 : 0 ≤ B + |s| / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1) := by positivity
  set Kb := (S + 2 * π * r) * (B + |s| / 2 * Real.sqrt (K * M₁) * (B ^ 2 + 1)) with hKbdef
  have hKb : Kb ≤ K * W * B₁ := by
    exact mul_le_mul hSr hB' hB'0 (by positivity)
  have hKb0 : 0 ≤ Kb := by positivity
  have hK3 : Real.sqrt ((K : ℝ) ^ 3 * m₄) ≤ (K : ℝ) ^ 2 * Real.sqrt m₄ := by
    rw [Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    have h := pow_le_pow_right₀ hKr (show 3 ≤ 4 by norm_num)
    linarith only [h, show ((K : ℝ) ^ 2) ^ 2 = (K : ℝ) ^ 4 by ring]
  have hs₃ : Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄) ≤ (N : ℝ) ^ 5 * (W * B₁) ^ 3 * Real.sqrt m₄ := by
    calc Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄) ≤ (K * W * B₁) ^ 3 * ((K : ℝ) ^ 2 * Real.sqrt m₄) :=
          mul_le_mul (pow_le_pow_left₀ hKb0 hKb 3) hK3 (Real.sqrt_nonneg _) (by positivity)
      _ = (K : ℝ) ^ 5 * (W * B₁) ^ 3 * Real.sqrt m₄ := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKNr 5) (by positivity)
  have hs₃0 : 0 ≤ Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄) := by positivity
  have hθs₃ : θ * (Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄)) ≤ 3 :=
    (mul_le_mul_of_nonneg_left hs₃ (by linarith only [hθ])).trans H2
  have hs₃3 : Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄) ≤ 3 :=
    le_trans (le_mul_of_one_le_left hs₃0 hθ) hθs₃
  have hs₄Q : Kb ^ 4 * ((K : ℝ) ^ 2 * m₄) ≤ (K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ := by
    calc Kb ^ 4 * ((K : ℝ) ^ 2 * m₄) ≤ (K * W * B₁) ^ 4 * ((K : ℝ) ^ 2 * m₄) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKb0 hKb 4) (by positivity)
      _ = _ := by ring
  have hQN : (K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ ≤ 1 / 2 := by
    refine le_trans ?_ H3
    apply mul_le_mul_of_nonneg_right _ hm₄.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKNr 6) (by positivity)
  have hSq : S * Real.sqrt (K * M₁) ≤ N * S₁ * Real.sqrt (N * M₁) := by
    have := mul_le_mul hS hsq hsq0 (by positivity)
    have h2 : (K : ℝ) * S₁ * Real.sqrt (N * M₁) ≤ N * S₁ * Real.sqrt (N * M₁) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right hKNr hS₁
    linarith only [this, h2]
  refine ⟨⟨hSq.trans HT, ?_, ?_, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hSq hB).trans HsB
  · calc Kb * Real.sqrt (K * M₁) ≤ K * W * B₁ * Real.sqrt (N * M₁) :=
          mul_le_mul hKb hsq hsq0 (by positivity)
      _ ≤ N * W * B₁ * Real.sqrt (N * M₁) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply mul_le_mul_of_nonneg_right _ hB₁
          exact mul_le_mul_of_nonneg_right hKNr hW
      _ ≤ 1 / 4 := HKb
  · show Kb ^ 3 * Real.sqrt ((K : ℝ) ^ 3 * m₄) / 6 + Kb ^ 4 * ((K : ℝ) ^ 2 * m₄) ≤ 1
    have := hs₄Q.trans hQN
    linarith only [this, hs₃3, hs₃0]
  -- tilt exponents
  have hS2 : S ^ 2 ≤ (K : ℝ) ^ 2 * S₁ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hS0 hS 2
  have hS3 : S ^ 3 ≤ (K : ℝ) ^ 3 * S₁ ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hS0 hS 3
  have hm3 : 0 ≤ |m3| := abs_nonneg _
  have hsa : 0 ≤ |s| := abs_nonneg _
  have hK23 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ hKr (by norm_num)
  have hτ₁ : (S ^ 2 * |m3| * (|s| / 2) + 2 / 9 * S ^ 3 * B ^ 3) * Real.sqrt ((K : ℝ) ^ 3 * m₄) ≤
      (K : ℝ) ^ 2 * ((N : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) * Real.sqrt m₄) := by
    have hin : S ^ 2 * |m3| * (|s| / 2) + 2 / 9 * S ^ 3 * B ^ 3 ≤
        (K : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) := by
      have h1 : S ^ 2 * |m3| * (|s| / 2) ≤ (K : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2) := by
        calc S ^ 2 * |m3| * (|s| / 2) = S ^ 2 * (|m3| * (|s| / 2)) := by ring
          _ ≤ ((K : ℝ) ^ 3 * S₁ ^ 2) * (|m3| * (|s| / 2)) :=
              mul_le_mul_of_nonneg_right (hS2.trans (mul_le_mul_of_nonneg_right hK23 (sq_nonneg S₁)))
                (by positivity)
          _ = _ := by ring
      have h2 : 2 / 9 * S ^ 3 * B ^ 3 ≤ (K : ℝ) ^ 3 * (S₁ ^ 3 * B ^ 3) := by
        have h0 : 0 ≤ S ^ 3 * B ^ 3 := by positivity
        calc 2 / 9 * S ^ 3 * B ^ 3 ≤ S ^ 3 * B ^ 3 := by linarith only [h0]
          _ ≤ ((K : ℝ) ^ 3 * S₁ ^ 3) * B ^ 3 := mul_le_mul_of_nonneg_right hS3 (by positivity)
          _ = _ := by ring
      have e : (K : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) =
          (K : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2) + (K : ℝ) ^ 3 * (S₁ ^ 3 * B ^ 3) := by ring
      rw [e]; exact add_le_add h1 h2
    have hin0 : 0 ≤ S ^ 2 * |m3| * (|s| / 2) + 2 / 9 * S ^ 3 * B ^ 3 := by positivity
    calc _ ≤ (K : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) * ((K : ℝ) ^ 2 * Real.sqrt m₄) :=
          mul_le_mul hin hK3 (Real.sqrt_nonneg _) (by positivity)
      _ = (K : ℝ) ^ 2 * ((K : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) * Real.sqrt m₄) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKNr 3) (by positivity)
  have hX : S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁) ≤ 1 := by
    have h1 : S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁) ≤
        (K : ℝ) * S₁ * (|s| / 2) * (B ^ 2 + 1) * (K * M₁) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (K : ℝ) * S₁ * (|s| / 2) * (B ^ 2 + 1) * (K * M₁) ≤
        (N : ℝ) ^ 2 * S₁ * |s| * (B ^ 2 + 1) * M₁ / 2 := by
      have hKK : (K : ℝ) * K ≤ (N : ℝ) ^ 2 := by
        have := mul_le_mul hKNr hKNr hK0 (by linarith only [hK0, hKNr])
        linarith only [this, show (N : ℝ) ^ 2 = N * N by ring]
      have hP : 0 ≤ S₁ * |s| * (B ^ 2 + 1) * M₁ / 2 := by positivity
      calc (K : ℝ) * S₁ * (|s| / 2) * (B ^ 2 + 1) * (K * M₁) = ((K : ℝ) * K) * (S₁ * |s| * (B ^ 2 + 1) * M₁ / 2) := by ring
        _ ≤ (N : ℝ) ^ 2 * (S₁ * |s| * (B ^ 2 + 1) * M₁ / 2) := mul_le_mul_of_nonneg_right hKK hP
        _ = _ := by ring
    exact (h1.trans h2).trans H4
  have hτ₂ : S * (|s| / 2) * (B ^ 2 + 1) * K * Real.exp (S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁)) ≤
      (K : ℝ) ^ 2 * (S₁ * |s| * (B ^ 2 + 1) * Real.exp 1 / 2) := by
    have h1 : S * (|s| / 2) * (B ^ 2 + 1) * K ≤ (K : ℝ) ^ 2 * (S₁ * |s| * (B ^ 2 + 1) / 2) := by
      have h := mul_le_mul_of_nonneg_right hS (by positivity : (0:ℝ) ≤ (|s| / 2) * (B ^ 2 + 1) * K)
      calc S * (|s| / 2) * (B ^ 2 + 1) * K = S * ((|s| / 2) * (B ^ 2 + 1) * K) := by ring
        _ ≤ K * S₁ * ((|s| / 2) * (B ^ 2 + 1) * K) := h
        _ = _ := by ring
    calc _ ≤ (K : ℝ) ^ 2 * (S₁ * |s| * (B ^ 2 + 1) / 2) * Real.exp 1 :=
          mul_le_mul h1 (Real.exp_le_exp.mpr hX) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hτ : (S ^ 2 * |m3| * (|s| / 2) + 2 / 9 * S ^ 3 * B ^ 3) * Real.sqrt ((K : ℝ) ^ 3 * m₄) +
      S * (|s| / 2) * (B ^ 2 + 1) * K * Real.exp (S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁)) *
        Real.exp (c * u₁ ^ 2) ≤ c * (2 * π ^ 2 * gA) * r ^ 2 / 4 := by
    have e2 := mul_le_mul_of_nonneg_right hτ₂ (Real.exp_pos (c * u₁ ^ 2)).le
    have e3 : (K : ℝ) ^ 2 * (S₁ * |s| * (B ^ 2 + 1) * Real.exp 1 / 2) * Real.exp (c * u₁ ^ 2) =
        (K : ℝ) ^ 2 * (S₁ * |s| * (B ^ 2 + 1) * Real.exp (1 + c * u₁ ^ 2) / 2) := by
      rw [Real.exp_add]; ring
    have h5 := mul_le_mul_of_nonneg_left H5 (by positivity : (0:ℝ) ≤ (K : ℝ) ^ 2)
    rw [hr2]
    have hcg0 : 0 ≤ cg * ρ₀ := mul_nonneg hcg.le hρ₀
    set X := (N : ℝ) ^ 3 * (S₁ ^ 2 * |m3| * |s| / 2 + S₁ ^ 3 * B ^ 3) * Real.sqrt m₄
    set Y := S₁ * |s| * (B ^ 2 + 1) * Real.exp (1 + c * u₁ ^ 2) / 2
    have hsum : (S ^ 2 * |m3| * (|s| / 2) + 2 / 9 * S ^ 3 * B ^ 3) * Real.sqrt ((K : ℝ) ^ 3 * m₄) +
        S * (|s| / 2) * (B ^ 2 + 1) * K * Real.exp (S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁)) *
          Real.exp (c * u₁ ^ 2) ≤ (K : ℝ) ^ 2 * X + (K : ℝ) ^ 2 * Y := by
      linarith only [hτ₁, e2, e3]
    have e4 : (K : ℝ) ^ 2 * (4 * (X + Y)) = 4 * ((K : ℝ) ^ 2 * X + (K : ℝ) ^ 2 * Y) := by ring
    have e5 : cg * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) / 4 = cg * ρ₀ / 4 + (K : ℝ) ^ 2 * (ρ₁ * cg) / 4 := by ring
    show _ ≤ cg * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) / 4
    linarith only [hsum, h5, e4, e5, hcg0]
  have hlogε : Real.exp (-Real.log (1 / ε)) = ε := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hεr : Real.exp (-(c * (2 * π ^ 2 * gA) * r ^ 2 / 4)) ≤ ε := by
    refine le_trans (Real.exp_le_exp.mpr ?_) H6
    rw [hr2]
    have h0 : 0 ≤ cg * (ρ₁ * (K : ℝ) ^ 2) := mul_nonneg hcg.le (by positivity)
    have e : cg * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) / 4 = cg * ρ₀ / 4 + cg * (ρ₁ * (K : ℝ) ^ 2) / 4 := by ring
    show -(cg * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) / 4) ≤ -(cg * ρ₀ / 4)
    linarith only [h0, e]
  -- plateau floor
  set x := π / (2 * π ^ 2 * (v : ℝ)) with hxdef
  have hx : 0 < x := by positivity
  have hXv : x ^ ((K : ℝ) / 2) ≤ Real.exp (N * |Real.log x| / 2) := by
    rw [Real.rpow_def_of_pos hx]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log x * ((K : ℝ) / 2) ≤ |Real.log x| * ((K : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : |Real.log x| * ((K : ℝ) / 2) ≤ |Real.log x| * ((N : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hKNr]) (abs_nonneg _)
    linarith only [h1, h2, show (N : ℝ) * |Real.log x| / 2 = |Real.log x| * ((N : ℝ) / 2) by ring]
  set τ₁v := (S ^ 2 * |m3| * (|s| / 2) + 2 / 9 * S ^ 3 * B ^ 3) * Real.sqrt ((K : ℝ) ^ 3 * m₄)
    with hτ₁v
  set τ₂v := S * (|s| / 2) * (B ^ 2 + 1) * K * Real.exp (S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁))
    with hτ₂v
  have hPK : c * (u₁ ^ 2 * gA ^ 2 / (4 * ((N : ℝ) ^ 2 * m₄))) ≤
      c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))) := by
    apply mul_le_mul_of_nonneg_left _ hc
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (K : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hK0 hKNr 2
    have h := mul_le_mul_of_nonneg_right this hm₄.le
    linarith only [h]
  have hrN : c * (2 * π ^ 2 * gA) * r ^ 2 / 4 ≤ cg * (ρ₀ + ρ₁ * (N : ℝ) ^ 2) / 4 := by
    rw [hr2]
    have : ρ₁ * (K : ℝ) ^ 2 ≤ ρ₁ * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hKNr 2) hρ₁
    have h := mul_le_mul_of_nonneg_left (add_le_add_left this ρ₀) hcg.le
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hεP : Real.exp τ₁v * Real.exp (τ₂v * Real.exp (c * u₁ ^ 2)) *
      (Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) * x ^ ((K : ℝ) / 2)) ≤ ε := by
    have e1 : Real.exp τ₁v * Real.exp (τ₂v * Real.exp (c * u₁ ^ 2)) *
        Real.exp (-(c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))))) =
        Real.exp (τ₁v + τ₂v * Real.exp (c * u₁ ^ 2) - c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄)))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
    calc _ = Real.exp (τ₁v + τ₂v * Real.exp (c * u₁ ^ 2) -
            c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄)))) * x ^ ((K : ℝ) / 2) := by
          rw [← e1]; ring
      _ ≤ Real.exp (τ₁v + τ₂v * Real.exp (c * u₁ ^ 2) -
            c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄)))) * Real.exp (N * |Real.log x| / 2) :=
          mul_le_mul_of_nonneg_left hXv (Real.exp_pos _).le
      _ = Real.exp (τ₁v + τ₂v * Real.exp (c * u₁ ^ 2) -
            c * (u₁ ^ 2 * gA ^ 2 / (4 * ((K : ℝ) ^ 2 * m₄))) + N * |Real.log x| / 2) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith only [hτ, hrN, hPK, H7])
      _ = ε := hlogε
  -- order-d tail
  have hβ₀ : S * Real.sqrt (K * M₁) * B + S * (|s| / 2 * (K * M₁)) * (B ^ 2 + 1) ≤ 2 := by
    have h1 : S * Real.sqrt (K * M₁) * B ≤ 1 := (mul_le_mul_of_nonneg_right hSq hB).trans HsB
    have h2 : S * (|s| / 2 * (K * M₁)) * (B ^ 2 + 1) = S * (|s| / 2) * (B ^ 2 + 1) * (K * M₁) := by ring
    linarith only [h1, h2, hX]
  have hKM : (K : ℝ) * M₁ ≤ 1 := by
    have h1 : (N : ℝ) * M₁ ≤ 1 := by
      have := pow_le_one₀ (n := 2) (Real.sqrt_nonneg ((N : ℝ) * M₁)) H1'
      rwa [Real.sq_sqrt (by positivity)] at this
    exact (mul_le_mul_of_nonneg_right hKNr hM₁).trans h1
  have hsKM : |s| * (K * M₁) ≤ 1 := by
    have : |s| * (K * M₁) = (|s| * Real.sqrt (K * M₁)) * Real.sqrt (K * M₁) := by
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [this]
    have h2 : Real.sqrt (K * M₁) ≤ 1 := hsq.trans H1'
    exact mul_le_one₀ hsK1 hsq0 h2
  have hβ₁ : 2 * π * (Real.sqrt (K * M₁) * B + |s| / 2 * (K * M₁) * (B ^ 2 + 1)) ≤ 2 * π * B₁ := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : Real.sqrt (K * M₁) ≤ 1 := hsq.trans H1'
    have h3 : Real.sqrt (K * M₁) * B ≤ B := mul_le_of_le_one_left hB h2
    have h4 : |s| / 2 * (K * M₁) * (B ^ 2 + 1) ≤ (B ^ 2 + 1) / 2 := by
      have e : |s| / 2 * (K * M₁) * (B ^ 2 + 1) = (|s| * (K * M₁)) * ((B ^ 2 + 1) / 2) := by ring
      rw [e]; exact mul_le_of_le_one_left (by positivity) hsKM
    simp only [B₁]; linarith only [h3, h4]
  have hβ : S * Real.sqrt (K * M₁) * B + S * (|s| / 2 * (K * M₁)) * (B ^ 2 + 1) +
      (2 * π * (Real.sqrt (K * M₁) * B + |s| / 2 * (K * M₁) * (B ^ 2 + 1))) ^ 2 /
        (4 * (π ^ 2 * lam K / d)) ≤ 2 + B₁ ^ 2 * d / l₀ := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hb1 : 0 ≤ 2 * π * (Real.sqrt (K * M₁) * B + |s| / 2 * (K * M₁) * (B ^ 2 + 1)) := by positivity
    have hsq1 := pow_le_pow_left₀ hb1 hβ₁ 2
    have e : (2 * π * B₁) ^ 2 / (4 * (π ^ 2 * lam K / d)) = B₁ ^ 2 * d / lam K := by
      field_simp; ring
    have h1 : (2 * π * (Real.sqrt (K * M₁) * B + |s| / 2 * (K * M₁) * (B ^ 2 + 1))) ^ 2 /
        (4 * (π ^ 2 * lam K / d)) ≤ B₁ ^ 2 * d / lam K := by
      rw [← e]; exact div_le_div_of_nonneg_right hsq1 (by positivity)
    have h2 : B₁ ^ 2 * d / lam K ≤ B₁ ^ 2 * d / l₀ :=
      div_le_div_of_nonneg_left (by positivity) hl₀ hl
    linarith only [hβ₀, h1, h2]
  have hεd : Real.exp 1 * (1 + n * Real.exp (S * Real.sqrt (K * M₁) * B +
        S * (|s| / 2 * (K * M₁)) * (B ^ 2 + 1) +
        (2 * π * (Real.sqrt (K * M₁) * B + |s| / 2 * (K * M₁) * (B ^ 2 + 1))) ^ 2 /
          (4 * (π ^ 2 * lam K / d)))) ^ d * Real.exp (-(π ^ 2 * lam K * r ^ 2 / 2)) ≤ ε := by
    set βb := 2 + B₁ ^ 2 * d / l₀
    have h1 : (1 + n * Real.exp (S * Real.sqrt (K * M₁) * B +
        S * (|s| / 2 * (K * M₁)) * (B ^ 2 + 1) +
        (2 * π * (Real.sqrt (K * M₁) * B + |s| / 2 * (K * M₁) * (B ^ 2 + 1))) ^ 2 /
          (4 * (π ^ 2 * lam K / d)))) ^ d ≤ Real.exp (d * Real.log (1 + n * Real.exp βb)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      apply pow_le_pow_left₀ (by positivity)
      have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hβ) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith only [this]
    have h2 : Real.exp (-(π ^ 2 * lam K * r ^ 2 / 2)) ≤ Real.exp (-(π ^ 2 * l₀ * ρ₀ / 2)) := by
      apply Real.exp_le_exp.mpr
      rw [hr2]
      have hh : l₀ * ρ₀ ≤ lam K * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) := by
        have a := mul_le_mul_of_nonneg_right hl hρ₀
        have b : 0 ≤ lam K * (ρ₁ * (K : ℝ) ^ 2) := by positivity
        linarith only [a, b, show lam K * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) = lam K * ρ₀ + lam K * (ρ₁ * (K : ℝ) ^ 2) by ring]
      have h := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ π ^ 2)
      linarith only [h, show π ^ 2 * lam K * (ρ₀ + ρ₁ * (K : ℝ) ^ 2) / 2 = π ^ 2 * (lam K * (ρ₀ + ρ₁ * (K : ℝ) ^ 2)) / 2 by ring,
        show π ^ 2 * l₀ * ρ₀ / 2 = π ^ 2 * (l₀ * ρ₀) / 2 by ring]
    calc _ ≤ Real.exp 1 * Real.exp (d * Real.log (1 + n * Real.exp βb)) *
          Real.exp (-(π ^ 2 * l₀ * ρ₀ / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2 (Real.exp_pos _).le
            (by positivity)
      _ = Real.exp (1 + d * Real.log (1 + n * Real.exp βb) - π ^ 2 * l₀ * ρ₀ / 2) := by
          rw [sub_eq_add_neg, Real.exp_add (1 + d * Real.log (1 + n * Real.exp βb)),
            Real.exp_add 1 (d * Real.log (1 + n * Real.exp βb))]
      _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith only [H8])
      _ = ε := hlogε
  have hQ1 : (K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ ≤ 1 := hQN.trans (by norm_num)
  have main := relXBound_le ν d hθ B c u₁ n v (lam K) gA r |s| M₁ m₄ |s| K hc hlpos hcg hm₄.le hQ1
    hε.le hs₃0 (hθs₃.trans (by norm_num)) hs₄Q hτ hεr hεP hεd
  refine main.trans ?_
  -- absorb the dimension factors
  set a1 := 1 + Real.sqrt (π / (2 * π ^ 2 * l₀))
  set a2 := 1 + Real.sqrt (π / (cg / 2))
  set a4 := 1 + Real.sqrt (π / (π ^ 2 * l₀ / 2))
  have ha1 : 1 ≤ a1 := by simp only [a1]; linarith only [Real.sqrt_nonneg (π / (2 * π ^ 2 * l₀))]
  have ha2 : 1 ≤ a2 := by simp only [a2]; linarith only [Real.sqrt_nonneg (π / (cg / 2))]
  have ha4 : 1 ≤ a4 := by simp only [a4]; linarith only [Real.sqrt_nonneg (π / (π ^ 2 * l₀ / 2))]
  have hX1 : (π / (2 * π ^ 2 * lam K)) ^ ((K : ℝ) / 2) ≤ a1 ^ K :=
    rpow_half_le _ _ (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left hl (by positivity))) K
  have hX2 : (π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((K : ℝ) / 2) ≤ a2 ^ K :=
    rpow_half_le _ _ (by positivity) le_rfl K
  have hX4 : (π / (π ^ 2 * lam K / 2)) ^ ((K : ℝ) / 2) ≤ a4 ^ K :=
    rpow_half_le _ _ (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by
        have := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ π ^ 2)
        linarith only [this])) K
  have hX10 : 0 ≤ (π / (2 * π ^ 2 * lam K)) ^ ((K : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  set C := Real.exp 1 * a1 * a2 * a4
  have hpows : ∀ a : ℝ, 1 ≤ a → a ≤ C → a ^ K ≤ C ^ K := fun a ha haC =>
    pow_le_pow_left₀ (by linarith only [ha]) haC K
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h124 : 1 ≤ a1 * a2 * a4 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 ha2) ha4
  have hC1 : Real.exp 1 ≤ C := by
    have h := le_mul_of_one_le_right (Real.exp_pos 1).le h124
    calc Real.exp 1 ≤ Real.exp 1 * (a1 * a2 * a4) := h
      _ = C := by simp only [C]; ring
  have ha1C : a1 ≤ C := by
    have h1 : 1 ≤ Real.exp 1 * a2 * a4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he1 ha2) ha4
    calc a1 ≤ a1 * (Real.exp 1 * a2 * a4) := le_mul_of_one_le_right (by linarith only [ha1]) h1
      _ = C := by simp only [C]; ring
  have ha2C : a2 ≤ C := by
    have h1 : 1 ≤ Real.exp 1 * a1 * a4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he1 ha1) ha4
    calc a2 ≤ a2 * (Real.exp 1 * a1 * a4) := le_mul_of_one_le_right (by linarith only [ha2]) h1
      _ = C := by simp only [C]; ring
  have ha4C : a4 ≤ C := by
    have h1 : 1 ≤ Real.exp 1 * a1 * a2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he1 ha1) ha2
    calc a4 ≤ a4 * (Real.exp 1 * a1 * a2) := le_mul_of_one_le_right (by linarith only [ha4]) h1
      _ = C := by simp only [C]; ring
  have hC1' : 1 ≤ C := he1.trans hC1
  have hCK : 1 ≤ C ^ K := one_le_pow₀ hC1'
  have heK : Real.exp K * a1 ^ K ≤ C ^ K := by
    rw [← Real.exp_one_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h24 : 1 ≤ a2 * a4 := one_le_mul_of_one_le_of_one_le ha2 ha4
    calc Real.exp 1 * a1 ≤ Real.exp 1 * a1 * (a2 * a4) := le_mul_of_one_le_right (by positivity) h24
      _ = C := by simp only [C]; ring
  have hQ : (K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ ≤ 720 * Real.exp K * ((W * B₁) ^ 4 * m₄) := by
    have h := pow_le_fact_exp K 6
    have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6] at h
    have h0 : 0 ≤ (W * B₁) ^ 4 * m₄ := by positivity
    calc (K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ = (K : ℝ) ^ 6 * ((W * B₁) ^ 4 * m₄) := by ring
      _ ≤ (720 * Real.exp K) * ((W * B₁) ^ 4 * m₄) := mul_le_mul_of_nonneg_right h h0
  have hθp : 0 ≤ Real.exp 1 / θ ^ (d + 1) :=
    div_nonneg (Real.exp_pos 1).le (pow_nonneg (by linarith only [hθ]) _)
  set Q₀ := (W * B₁) ^ 4 * m₄
  have hQ₀ : 0 ≤ Q₀ := by positivity
  set X1 := (π / (2 * π ^ 2 * lam K)) ^ ((K : ℝ) / 2)
  have hA : 2 * Real.exp 3 * ((K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄) * X1 ≤ 2 * Real.exp 3 * 720 * Q₀ * C ^ K := by
    have h1 := mul_le_mul hQ hX1 hX10 (by positivity)
    have h2 : 720 * Real.exp K * Q₀ * a1 ^ K ≤ 720 * Q₀ * C ^ K := by
      calc 720 * Real.exp K * Q₀ * a1 ^ K = (720 * Q₀) * (Real.exp K * a1 ^ K) := by ring
        _ ≤ (720 * Q₀) * C ^ K := mul_le_mul_of_nonneg_left heK (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0:ℝ) ≤ 2 * Real.exp 3)
    calc 2 * Real.exp 3 * ((K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄) * X1 =
          2 * Real.exp 3 * ((K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄ * X1) := by ring
      _ ≤ 2 * Real.exp 3 * (720 * Q₀ * C ^ K) := h3
      _ = _ := by ring
  have hB2 : Real.exp 1 / θ ^ (d + 1) * X1 ≤ Real.exp 1 / θ ^ (d + 1) * C ^ K :=
    mul_le_mul_of_nonneg_left (hX1.trans (hpows a1 ha1 ha1C)) hθp
  have T1 : (2 * Real.exp 3 * ((K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄) + Real.exp 1 / θ ^ (d + 1)) * X1 ≤
      (2 * Real.exp 3 * 720 * Q₀ + Real.exp 1 / θ ^ (d + 1)) * C ^ K := by
    calc _ = 2 * Real.exp 3 * ((K : ℝ) ^ 6 * (W * B₁) ^ 4 * m₄) * X1 + Real.exp 1 / θ ^ (d + 1) * X1 := by ring
      _ ≤ 2 * Real.exp 3 * 720 * Q₀ * C ^ K + Real.exp 1 / θ ^ (d + 1) * C ^ K := add_le_add hA hB2
      _ = _ := by ring
  have T2 : ε * ((π / (c * (2 * π ^ 2 * gA) / 2)) ^ ((K : ℝ) / 2) + 1 +
      (π / (π ^ 2 * lam K / 2)) ^ ((K : ℝ) / 2)) ≤ 3 * ε * C ^ K := by
    have h2 := hX2.trans (hpows a2 ha2 ha2C)
    have h4 := hX4.trans (hpows a4 ha4 ha4C)
    calc _ ≤ ε * (3 * C ^ K) := mul_le_mul_of_nonneg_left (by linarith only [h2, h4, hCK]) hε.le
      _ = _ := by ring
  calc _ ≤ (2 * Real.exp 3 * 720 * Q₀ + Real.exp 1 / θ ^ (d + 1)) * C ^ K + 3 * ε * C ^ K :=
        add_le_add T1 T2
    _ = _ := by simp only [Q₀, C]; ring

end Section811
end OrdinaryWildThreeHalves
