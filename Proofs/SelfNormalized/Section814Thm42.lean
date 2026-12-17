/-
  **Theorem 4.2 at the relaxed rate, end to end, from named inputs** (Debraj's decision,
  2026-12-10: close now with the remaining analytic estimates as named inputs, then discharge).

  `RelaxedInputs n p P ν η a` collects, at one sample size, dimension, law pair and level:
  * the (W2) gate: half-sample widths `wt, f, wt', g` (Lemma 8.13.1/8.13.2 shape);
  * for every gated parent `x` and central level `b`, the inner ingredients
    (`InnerIngredients`: (W3)/(W5) retained comparison, Lemma 8.11.3 deletion, (8.12.1) moved inner
    experiment, §8.13 crossing costs) and the bounds `u, v` on the signed shift and its width;
  * the outer level data at the two bracketing levels (`OuterLevelData`: outer (W5), (W7) moved
    outer experiment, crossing costs).
  `Thm42RelaxedInputs` asks for these with constants uniform in `n, p, P, ν, a` under (4.6), (M) and
  `p ≤ exp(n^β)`. `thm42_relaxed` then gives `|e₂⁺(a)| ≤ C (D²/n + L³/n)` (`DoubleCoverageClaimR`).
-/
import SelfNormalized.Section814Relaxed
import SelfNormalized.Section812Cancel

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open DoubleWild

open Classical in
/-- **Theorem 4.2 from the inner ingredients and outer data, relaxed rate.** -/
theorem thm42_relaxed_of_ingredients {n p : ℕ} [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a Cc : ℝ} (hη : 0 < η) (ha : a ∈ Set.Icc η (1 - η))
    {m m' : ℕ} {V Gs : ℝ} (wt : Fin m → ℝ) (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ)
    (g : Fin m' → Vec p → ℝ) (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
    (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)
    (I : Finset (Fin n)) {Wt Wt' Gm S2 m₀ : ℝ}
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ Gm) (hG0 : 0 ≤ Gm) (hm₀ : 0 < m₀)
    (u v : Rows n p → ℝ)
    (ing : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
      ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), InnerIngredients ν x b (v x))
    (u_nonneg : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ u x)
    (u_le : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, u x ≤ 1 / 4)
    (v_nonneg : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ v x)
    (gate : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
      u x + 2 * (v x + u x ^ 2) ≤ η / 2)
    (c_bdd : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
      ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), |(ing x hx b hb).shift| ≤ u x)
    (c_lip : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
      ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), ∀ b' (hb' : b' ∈ Set.Icc (η / 2) (1 - η / 2)),
      |(ing x hx b hb).shift - (ing x hx b' hb').shift| ≤ u x * |b - b'|)
    (upper : OuterLevelData P ν (fun x => a - (if h : x ∈
        {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
        a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) +
        2 * (v x + u x ^ 2)) a (Cc * rateR n p))
    (lower : OuterLevelData P ν (fun x => a - (if h : x ∈
        {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
        a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) -
        2 * (v x + u x ^ 2)) a (Cc * rateR n p)) :
    |doubleCoverage (n := n) P ν η a - a| ≤ ((Wt * S2 + Wt' * Gm) / m₀ + 2 * Cc) * rateR n p :=
  abs_e2_le_relaxed hη ha wt f wt' g fm fb gm g0 gb I hwt hwt' hWt hWt' hS hS0 hG hG0 hm₀
    (gatedInputsOf P ν η a (rateR n p) Cc _ u v ing u_nonneg u_le v_nonneg gate c_bdd c_lip
      upper lower)

open Classical in
/-- **Named inputs of Theorem 4.2 at one `(n, p, P, ν, a)`.** -/
structure RelaxedInputs (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) (η a : ℝ) where
  m : ℕ
  m' : ℕ
  V : ℝ
  Gs : ℝ
  wt : Fin m → ℝ
  f : Fin m → Vec p → ℝ
  wt' : Fin m' → ℝ
  g : Fin m' → Vec p → ℝ
  fm : ∀ k, Measurable (f k)
  fb : ∀ k x, |f k x| ≤ V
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
  hwt : ∀ k, 0 ≤ wt k
  hwt' : ∀ j, 0 ≤ wt' j
  hWt : ∑ k, wt k ≤ Wt
  hWt' : ∑ j, wt' j ≤ Wt'
  hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2
  hS0 : 0 ≤ S2
  hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ Gm
  hG0 : 0 ≤ Gm
  hm₀ : 0 < m₀
  u : Rows n p → ℝ
  v : Rows n p → ℝ
  ing : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), InnerIngredients ν x b (v x)
  u_nonneg : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ u x
  u_le : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, u x ≤ 1 / 4
  v_nonneg : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ v x
  gate : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    u x + 2 * (v x + u x ^ 2) ≤ η / 2
  c_bdd : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), |(ing x hx b hb).shift| ≤ u x
  c_lip : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), ∀ b' (hb' : b' ∈ Set.Icc (η / 2) (1 - η / 2)),
    |(ing x hx b hb).shift - (ing x hx b' hb').shift| ≤ u x * |b - b'|
  upper : OuterLevelData P ν (fun x => a - (if h : x ∈
      {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
      a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) +
      2 * (v x + u x ^ 2)) a (Cc * rateR n p)
  lower : OuterLevelData P ν (fun x => a - (if h : x ∈
      {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
      a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) -
      2 * (v x + u x ^ 2)) a (Cc * rateR n p)

/-- The constant delivered by a set of named inputs. -/
def RelaxedInputs.const {n p : ℕ} [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a : ℝ} (R : RelaxedInputs n p P ν η a) : ℝ :=
  (R.Wt * R.S2 + R.Wt' * R.Gm) / R.m₀ + 2 * R.Cc

theorem RelaxedInputs.bound {n p : ℕ} [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a : ℝ} (R : RelaxedInputs n p P ν η a) (hη : 0 < η)
    (ha : a ∈ Set.Icc η (1 - η)) :
    |doubleCoverage (n := n) P ν η a - a| ≤ R.const * rateR n p :=
  thm42_relaxed_of_ingredients hη ha R.wt R.f R.wt' R.g R.fm R.fb R.gm R.g0 R.gb R.I R.hwt R.hwt'
    R.hWt R.hWt' R.hS R.hS0 R.hG R.hG0 R.hm₀ R.u R.v R.ing R.u_nonneg R.u_le R.v_nonneg R.gate
    R.c_bdd R.c_lip R.upper R.lower

open Classical in
/-- **Named inputs, refined**: the shift bounds `c_bdd`, `c_lip` replaced by a common Gaussian
CDF `G = gaussianMaxCDF A₀ x` with slope `f₀ x`, and a shift function `Φ x` (shift `= Φ x (t)`)
bounded by `u x` and `LΦ x`-Lipschitz with `LΦ x / f₀ x ≤ u x` (Lemma 8.10.1 shape). -/
structure RelaxedInputs2 (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) (η a : ℝ) where
  m : ℕ
  m' : ℕ
  V : ℝ
  Gs : ℝ
  wt : Fin m → ℝ
  f : Fin m → Vec p → ℝ
  wt' : Fin m' → ℝ
  g : Fin m' → Vec p → ℝ
  fm : ∀ k, Measurable (f k)
  fb : ∀ k x, |f k x| ≤ V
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
  hwt : ∀ k, 0 ≤ wt k
  hwt' : ∀ j, 0 ≤ wt' j
  hWt : ∑ k, wt k ≤ Wt
  hWt' : ∑ j, wt' j ≤ Wt'
  hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2
  hS0 : 0 ≤ S2
  hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ Gm
  hG0 : 0 ≤ Gm
  hm₀ : 0 < m₀
  u : Rows n p → ℝ
  v : Rows n p → ℝ
  ing : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), InnerIngredients ν x b (v x)
  u_nonneg : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ u x
  u_le : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, u x ≤ 1 / 4
  v_nonneg : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ v x
  gate : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    u x + 2 * (v x + u x ^ 2) ≤ η / 2
  A₀ : Rows n p → Matrix (Fin p) (Fin p) ℝ
  Iv : Rows n p → Set ℝ
  f₀ : Rows n p → ℝ
  LΦ : Rows n p → ℝ
  Φ : Rows n p → ℝ → ℝ
  hA : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), (ing x hx b hb).A = A₀ x
  hf₀ : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 < f₀ x
  hLΦ : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}, 0 ≤ LΦ x
  hslope : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    ∀ t₁ ∈ Iv x, ∀ t₂ ∈ Iv x, t₁ ≤ t₂ →
      f₀ x * (t₂ - t₁) ≤ gaussianMaxCDF (A₀ x) t₂ - gaussianMaxCDF (A₀ x) t₁
  hΦ : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    ∀ t ∈ Iv x, |Φ x t| ≤ u x
  hΦL : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    ∀ t ∈ Iv x, ∀ t' ∈ Iv x, |Φ x t - Φ x t'| ≤ LΦ x * |t - t'|
  hLu : ∀ x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀},
    LΦ x / f₀ x ≤ u x
  hI : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), (ing x hx b hb).t ∈ Iv x
  hsh : ∀ x (hx : x ∈ {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}),
    ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)), (ing x hx b hb).shift = Φ x (ing x hx b hb).t
  upper : OuterLevelData P ν (fun x => a - (if h : x ∈
      {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
      a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) +
      2 * (v x + u x ^ 2)) a (Cc * rateR n p)
  lower : OuterLevelData P ν (fun x => a - (if h : x ∈
      {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
      a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) -
      2 * (v x + u x ^ 2)) a (Cc * rateR n p)


/-- **The refined inputs give the named inputs** (`c_bdd`, `c_lip` from `ingredients_shift_bounds`). -/
def RelaxedInputs2.toInputs {n p : ℕ} [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a : ℝ} (R : RelaxedInputs2 n p P ν η a) :
    RelaxedInputs n p P ν η a where
  m := R.m
  m' := R.m'
  V := R.V
  Gs := R.Gs
  wt := R.wt
  f := R.f
  wt' := R.wt'
  g := R.g
  fm := R.fm
  fb := R.fb
  gm := R.gm
  g0 := R.g0
  gb := R.gb
  I := R.I
  Wt := R.Wt
  Wt' := R.Wt'
  Gm := R.Gm
  S2 := R.S2
  m₀ := R.m₀
  Cc := R.Cc
  hwt := R.hwt
  hwt' := R.hwt'
  hWt := R.hWt
  hWt' := R.hWt'
  hS := R.hS
  hS0 := R.hS0
  hG := R.hG
  hG0 := R.hG0
  hm₀ := R.hm₀
  u := R.u
  v := R.v
  ing := R.ing
  u_nonneg := R.u_nonneg
  u_le := R.u_le
  v_nonneg := R.v_nonneg
  gate := R.gate
  c_bdd := fun x hx b hb =>
    (ingredients_shift_bounds (R.ing x hx) (gaussianMaxCDF (R.A₀ x)) (R.Φ x) (R.hf₀ x hx)
      (R.hLΦ x hx) (R.hslope x hx) (R.hΦ x hx) (R.hΦL x hx)
      (fun b hb => by rw [← R.hA x hx b hb]; exact (R.ing x hx b hb).hGt)
      (R.hI x hx) (R.hsh x hx)).1 b hb
  c_lip := fun x hx b hb b' hb' =>
    ((ingredients_shift_bounds (R.ing x hx) (gaussianMaxCDF (R.A₀ x)) (R.Φ x) (R.hf₀ x hx)
      (R.hLΦ x hx) (R.hslope x hx) (R.hΦ x hx) (R.hΦL x hx)
      (fun b hb => by rw [← R.hA x hx b hb]; exact (R.ing x hx b hb).hGt)
      (R.hI x hx) (R.hsh x hx)).2 b hb b' hb').trans
      (mul_le_mul_of_nonneg_right (R.hLu x hx) (abs_nonneg _))
  upper := R.upper
  lower := R.lower

/-- **Named-input hypothesis for Theorem 4.2**: the inputs exist with a constant uniform in
`n, p, P, ν, a` under (4.6), (M) and `p ≤ exp(n^β)`. -/
def Thm42RelaxedInputs (β M κ K B η Cstar bC ρ : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ), dataClass P M κ K → ProjCramer P Cstar bC ρ n →
    skewWeightClass ν B → (p : ℝ) ≤ exp ((n : ℝ) ^ β) →
    ∀ a ∈ Set.Icc η (1 - η), ∃ R : RelaxedInputs n p P ν η a, R.const ≤ C₀

/-- **Theorem 4.2, relaxed rate**: `|e₂⁺(a)| ≤ C (D²/n + L³/n)` uniformly. -/
def DoubleCoverageClaimR (β M κ K B η Cstar bC ρ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ), dataClass P M κ K → ProjCramer P Cstar bC ρ n →
    skewWeightClass ν B → (p : ℝ) ≤ exp ((n : ℝ) ^ β) →
    ∀ a ∈ Set.Icc η (1 - η), |doubleCoverage (n := n) P ν η a - a| ≤ C * rateR n p

theorem rateR_nonneg (n p : ℕ) [NeZero p] : 0 ≤ rateR n p := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  unfold rateR rate2 logSize
  have h1 : 0 ≤ (1 + log p) ^ 3 / n :=
    div_nonneg (pow_nonneg (by linarith [log_nonneg hp]) 3) (Nat.cast_nonneg n)
  have h2 : 0 ≤ (1 + log n + log p) ^ 2 / n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
  linarith

/-- **Theorem 4.2 (relaxed rate) from the named inputs.** -/
theorem thm42_relaxed {β M κ K B η Cstar bC ρ : ℝ} (hη : 0 < η)
    (H : Thm42RelaxedInputs β M κ K B η Cstar bC ρ) :
    DoubleCoverageClaimR β M κ K B η Cstar bC ρ := by
  obtain ⟨C₀, hC₀⟩ := H
  refine ⟨C₀, fun n p _ _ P ν hd hc hw hp a ha => ?_⟩
  obtain ⟨R, hR⟩ := hC₀ n p P ν hd hc hw hp a ha
  exact (R.bound hη ha).trans (mul_le_mul_of_nonneg_right hR (rateR_nonneg n p))

/-- The refined named-input hypothesis (shift bounds from `Φ`). -/
def Thm42RelaxedInputs2 (β M κ K B η Cstar bC ρ : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ), dataClass P M κ K → ProjCramer P Cstar bC ρ n →
    skewWeightClass ν B → (p : ℝ) ≤ exp ((n : ℝ) ^ β) →
    ∀ a ∈ Set.Icc η (1 - η), ∃ R : RelaxedInputs2 n p P ν η a, R.toInputs.const ≤ C₀

theorem thm42_inputs_of_inputs2 {β M κ K B η Cstar bC ρ : ℝ}
    (H : Thm42RelaxedInputs2 β M κ K B η Cstar bC ρ) : Thm42RelaxedInputs β M κ K B η Cstar bC ρ := by
  obtain ⟨C₀, hC₀⟩ := H
  exact ⟨C₀, fun n p _ _ P ν hd hc hw hp a ha => by
    obtain ⟨R, hR⟩ := hC₀ n p P ν hd hc hw hp a ha
    exact ⟨R.toInputs, hR⟩⟩

/-- **Theorem 4.2 (relaxed rate) from the refined named inputs.** -/
theorem thm42_relaxed2 {β M κ K B η Cstar bC ρ : ℝ} (hη : 0 < η)
    (H : Thm42RelaxedInputs2 β M κ K B η Cstar bC ρ) :
    DoubleCoverageClaimR β M κ K B η Cstar bC ρ :=
  thm42_relaxed hη (thm42_inputs_of_inputs2 H)

end Section811
end OrdinaryWildThreeHalves
