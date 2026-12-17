/-
  **Theorem 4.2 (relaxed rate), sixth-moment data class, general inner kept set.** As
  Section814Thm42FG but the inner crossing is charged by the half-sample weight crossing
  (`InnerFactoryDataH`, fixed Markov margin) instead of the shrinking-margin Markov step.
-/
import SelfNormalized.Section814InnerHalf
import SelfNormalized.Section814Thm42F

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open DoubleWild

open Classical in
/-- **Named inputs with explicit inner data.** -/
structure RelaxedInputsH (n m : ℕ) [NeZero n] (P : ProbabilityMeasure (Vec (m + 1)))
    (ν : ProbabilityMeasure ℝ) (η a : ℝ) where
  k : ℕ
  k' : ℕ
  V : ℝ
  Gs : ℝ
  wt : Fin k → ℝ
  f : Fin k → Vec (m + 1) → ℝ
  wt' : Fin k' → ℝ
  g : Fin k' → Vec (m + 1) → ℝ
  fm : ∀ j, Measurable (f j)
  fb : ∀ j x, |f j x| ≤ V
  gm : ∀ j, Measurable (g j)
  g0 : ∀ j x, 0 ≤ g j x
  gb : ∀ j x, |g j x| ≤ Gs
  I : Finset (Fin n)
  Wt : ℝ
  Wt' : ℝ
  Gm : ℝ
  S2 : ℝ
  m₀ : ℝ
  Cc : ℝ
  Ce : ℝ
  hwt : ∀ j, 0 ≤ wt j
  hwt' : ∀ j, 0 ≤ wt' j
  hWt : ∑ j, wt j ≤ Wt
  hWt' : ∑ j, wt' j ≤ Wt'
  hS : ∀ j, (∫ y, f j y ^ 2 ∂(P : Measure (Vec (m + 1)))) ≤ S2
  hS0 : 0 ≤ S2
  hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec (m + 1)))) ≤ Gm
  hG0 : 0 ≤ Gm
  hm₀ : 0 < m₀
  G' : Set (Rows n (m + 1))
  hG' : (sample P n).real G'ᶜ ≤ Ce * rateR n (m + 1)
  u : Rows n (m + 1) → ℝ
  v : Rows n (m + 1) → ℝ
  ingF : ∀ x ∈ gateSet P wt f wt' g I m₀ G', ∀ b ∈ Set.Icc (η / 2) (1 - η / 2),
    InnerFactoryDataH ν x b (v x)
  u_nonneg : ∀ x ∈ gateSet P wt f wt' g I m₀ G', 0 ≤ u x
  u_le : ∀ x ∈ gateSet P wt f wt' g I m₀ G', u x ≤ 1 / 4
  v_nonneg : ∀ x ∈ gateSet P wt f wt' g I m₀ G', 0 ≤ v x
  gate : ∀ x ∈ gateSet P wt f wt' g I m₀ G', u x + 2 * (v x + u x ^ 2) ≤ η / 2
  A₀ : Rows n (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  Iv : Rows n (m + 1) → Set ℝ
  f₀ : Rows n (m + 1) → ℝ
  LΦ : Rows n (m + 1) → ℝ
  Φ : Rows n (m + 1) → ℝ → ℝ
  hA : ∀ x (hx : x ∈ gateSet P wt f wt' g I m₀ G'),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), (ingF x hx b hb).toIngredientsH.A = A₀ x
  hf₀ : ∀ x ∈ gateSet P wt f wt' g I m₀ G', 0 < f₀ x
  hLΦ : ∀ x ∈ gateSet P wt f wt' g I m₀ G', 0 ≤ LΦ x
  hslope : ∀ x ∈ gateSet P wt f wt' g I m₀ G',
    ∀ t₁ ∈ Iv x, ∀ t₂ ∈ Iv x, t₁ ≤ t₂ →
      f₀ x * (t₂ - t₁) ≤ gaussianMaxCDF (A₀ x) t₂ - gaussianMaxCDF (A₀ x) t₁
  hΦ : ∀ x ∈ gateSet P wt f wt' g I m₀ G', ∀ t ∈ Iv x, |Φ x t| ≤ u x
  hΦL : ∀ x ∈ gateSet P wt f wt' g I m₀ G',
    ∀ t ∈ Iv x, ∀ t' ∈ Iv x, |Φ x t - Φ x t'| ≤ LΦ x * |t - t'|
  hLu : ∀ x ∈ gateSet P wt f wt' g I m₀ G', LΦ x / f₀ x ≤ u x
  hI : ∀ x (hx : x ∈ gateSet P wt f wt' g I m₀ G'),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), (ingF x hx b hb).toIngredientsH.t ∈ Iv x
  hsh : ∀ x (hx : x ∈ gateSet P wt f wt' g I m₀ G'),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)),
      (ingF x hx b hb).toIngredientsH.shift = Φ x (ingF x hx b hb).toIngredientsH.t
  upper : OuterLevelData P ν (fun x => a - (if h : x ∈ gateSet P wt f wt' g I m₀ G' ∧
      a ∈ Set.Icc (η / 2) (1 - η / 2) then (ingF x h.1 a h.2).toIngredientsH.shift else 0) +
      2 * (v x + u x ^ 2)) a (Cc * rateR n (m + 1))
  lower : OuterLevelData P ν (fun x => a - (if h : x ∈ gateSet P wt f wt' g I m₀ G' ∧
      a ∈ Set.Icc (η / 2) (1 - η / 2) then (ingF x h.1 a h.2).toIngredientsH.shift else 0) -
      2 * (v x + u x ^ 2)) a (Cc * rateR n (m + 1))

namespace RelaxedInputsH

/-- The constant delivered. -/
def const {n m : ℕ} [NeZero n] {P : ProbabilityMeasure (Vec (m + 1))} {ν : ProbabilityMeasure ℝ}
    {η a : ℝ} (R : RelaxedInputsH n m P ν η a) : ℝ :=
  (R.Wt * R.S2 + R.Wt' * R.Gm) / R.m₀ + R.Ce + 2 * R.Cc

open Classical in
/-- **Theorem 4.2 (relaxed rate, sixth moment) from explicit inner data with a general inner kept set.** -/
theorem bound {n m : ℕ} [NeZero n] {P : ProbabilityMeasure (Vec (m + 1))} {ν : ProbabilityMeasure ℝ}
    {η a : ℝ} (R : RelaxedInputsH n m P ν η a) (hη : 0 < η) (ha : a ∈ Set.Icc η (1 - η)) :
    |doubleCoverage (n := n) P ν η a - a| ≤ R.const * rateR n (m + 1) := by
  let ing : ∀ x ∈ gateSet P R.wt R.f R.wt' R.g R.I R.m₀ R.G', ∀ b ∈ Set.Icc (η / 2) (1 - η / 2),
      InnerIngredients ν x b (R.v x) := fun x hx b hb => (R.ingF x hx b hb).toIngredientsH
  have hsb := fun x (hx : x ∈ gateSet P R.wt R.f R.wt' R.g R.I R.m₀ R.G') =>
    ingredients_shift_bounds (ing x hx) (gaussianMaxCDF (R.A₀ x)) (R.Φ x) (R.hf₀ x hx)
      (R.hLΦ x hx) (R.hslope x hx) (R.hΦ x hx) (R.hΦL x hx)
      (fun b hb => by
        show gaussianMaxCDF (R.A₀ x) (R.ingF x hx b hb).toIngredientsH.t = b
        rw [← R.hA x hx b hb]; exact (R.ingF x hx b hb).toIngredientsH.hGt)
      (R.hI x hx) (R.hsh x hx)
  exact abs_e2_le_relaxed_extra hη ha R.wt R.f R.wt' R.g R.fm R.fb R.gm R.g0 R.gb R.I R.hwt R.hwt'
    R.hWt R.hWt' R.hS R.hS0 R.hG R.hG0 R.hm₀ R.G' R.hG'
    (gatedInputsOf P ν η a (rateR n (m + 1)) R.Cc _ R.u R.v ing R.u_nonneg R.u_le R.v_nonneg R.gate
      (fun x hx b hb => (hsb x hx).1 b hb)
      (fun x hx b hb b' hb' => ((hsb x hx).2 b hb b' hb').trans
        (mul_le_mul_of_nonneg_right (R.hLu x hx) (abs_nonneg _)))
      R.upper R.lower)

end RelaxedInputsH

/-- Named inputs with explicit inner data, uniform constant (dimension `p = m + 1`). -/
def Thm42RelaxedInputsH (β M κ K M₆ B η Cstar bC ρ : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ (n m : ℕ) [NeZero n] (P : ProbabilityMeasure (Vec (m + 1)))
    (ν : ProbabilityMeasure ℝ), dataClass6 P M κ K M₆ → ProjCramer P Cstar bC ρ n →
    skewWeightClass ν B → ((m + 1 : ℕ) : ℝ) ≤ exp ((n : ℝ) ^ β) →
    ∀ a ∈ Set.Icc η (1 - η), ∃ R : RelaxedInputsH n m P ν η a, R.const ≤ C₀

/-- **Theorem 4.2 (relaxed rate, sixth moment) from explicit inner data with a general inner kept set.** -/
theorem thm42_relaxedH {β M κ K M₆ B η Cstar bC ρ : ℝ} (hη : 0 < η)
    (H : Thm42RelaxedInputsH β M κ K M₆ B η Cstar bC ρ) :
    ∃ C : ℝ, ∀ (n m : ℕ) [NeZero n] (P : ProbabilityMeasure (Vec (m + 1)))
      (ν : ProbabilityMeasure ℝ), dataClass6 P M κ K M₆ → ProjCramer P Cstar bC ρ n →
      skewWeightClass ν B → ((m + 1 : ℕ) : ℝ) ≤ exp ((n : ℝ) ^ β) →
      ∀ a ∈ Set.Icc η (1 - η), |doubleCoverage (n := n) P ν η a - a| ≤ C * rateR n (m + 1) := by
  obtain ⟨C₀, hC₀⟩ := H
  refine ⟨C₀, fun n m _ P ν hd hc hw hp a ha => ?_⟩
  obtain ⟨R, hR⟩ := hC₀ n m P ν hd hc hw hp a ha
  exact (R.bound hη ha).trans (mul_le_mul_of_nonneg_right hR (rateR_nonneg n (m + 1)))

end Section811
end OrdinaryWildThreeHalves
