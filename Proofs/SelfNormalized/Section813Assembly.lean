/-
  §8.13 assembly: `GatedInputs` from the per-level inner ingredients. For every parent `x` in the
  gate and level `b` in the enlarged interval, `InnerIngredients` holds the inputs of
  `innerLevelOf` (the full-dimension expansions, the (W3) linearization entering through
  `retained`, deletion and crossing); the signed shift is `c_x(b) = C''(t) - h₀ g(t)`
  (`InnerIngredients.shift`). `gatedInputsOf` builds `GatedInputs` from them, the bounds on `c`,
  and the outer level data; `thm42_of_ingredients` is the resulting Theorem 4.2 bound.
-/
import SelfNormalized.Section812Crossing
import SelfNormalized.Section813Wiring

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- The inputs of `innerLevelOf` at parent `x` and level `b`. -/
structure InnerIngredients {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (b v : ℝ) where
  A : Matrix (Fin p) (Fin p) ℝ
  Bm : Matrix (Fin p) (Fin p) ℝ
  lam : ℝ
  hl : 0 < lam
  hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
    ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2
  t : ℝ
  c : ℝ
  f₀ : ℝ
  h₀ : ℝ
  K : ℝ
  R : ℝ
  L : ℝ
  Em : ℝ
  Edel : ℝ
  α : Vec n
  β : Vec n
  S : Finset (Fin p)
  E₁ : Vec n → ℝ
  E₂ : Vec n → ℝ
  bad : Set (Vec n)
  C : ℝ → ℝ
  hK : 0 ≤ K
  hD : DensityLip lam Bm t K R
  hR : |h₀| ≤ R
  hf : 0 < f₀
  hGt : gaussianMaxCDF A t = b
  hE : ∀ w ∉ bad, 0 < E₁ w + E₂ w
  slopeR : ∀ w ∉ bad, gaussianMaxCDF A t + f₀ * (2 * (E₁ w + E₂ w) / f₀) ≤
    gaussianMaxCDF A (t + 2 * (E₁ w + E₂ w) / f₀)
  slopeL : ∀ w ∉ bad, gaussianMaxCDF A (t - 2 * (E₁ w + E₂ w) / f₀) ≤
    gaussianMaxCDF A t - f₀ * (2 * (E₁ w + E₂ w) / f₀)
  retained : ∀ w ∉ bad, ∀ s ∈ ({t - (h₀ + liftSum α β w) + 2 * (E₁ w + E₂ w) / f₀,
      t - (h₀ + liftSum α β w) - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
    |retainedFitCDF ν c (resample x w) s - gaussianMaxCDF A (s + (h₀ + liftSum α β w))| ≤ E₁ w
  deletion : ∀ w ∉ bad, ∀ s ∈ ({t - (h₀ + liftSum α β w) + 2 * (E₁ w + E₂ w) / f₀,
      t - (h₀ + liftSum α β w) - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
    |retainedFitCDF ν c (resample x w) s - fitCDF ν (resample x w) s| ≤ E₂ w
  hfull : |maskCDF (sample ν n) S (movedCols x α β) (t - h₀) - gaussianMaxCDF A (t - h₀) -
    C (t - h₀)| ≤ Em
  hdel : ∑ j ∈ univ.filter (fun j => j ∉ S),
      (sample ν n).real {w | t - h₀ < movedCols x α β w j} ≤ Edel
  hC : |C (t - h₀) - C t| ≤ L * |h₀|
  crossing : (Em + Edel + K * h₀ ^ 2 + L * |h₀|) + (sample ν n).real bad +
    (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
      2 * (2 * E₁ w / f₀)} +
    (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
      2 * (2 * E₂ w / f₀)} ≤ v

namespace InnerIngredients

variable {n p : ℕ} [NeZero p] {ν : ProbabilityMeasure ℝ} {x : Rows n p} {b v : ℝ}

/-- The signed shift `c_x(b) = C''(t) - h₀ g(t)`. -/
def shift (I : InnerIngredients ν x b v) : ℝ := I.C I.t - I.h₀ * gt I.lam I.Bm I.t

/-- The inner level data. -/
def toLevel (I : InnerIngredients ν x b v) : DoubleWild.InnerLevelData ν x b (b + I.shift) v :=
  innerLevelOf ν x I.A I.Bm I.hl I.hcov b v I.t I.c I.f₀ I.h₀ I.K I.R I.L I.Em I.Edel I.α I.β I.S
    I.E₁ I.E₂ I.bad I.C I.hK I.hD I.hR I.hf I.hGt I.hE I.slopeR I.slopeL I.retained I.deletion
    I.hfull I.hdel I.hC I.crossing

end InnerIngredients

open Classical in
/-- **`GatedInputs` from the inner ingredients.** -/
def gatedInputsOf {n p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) (η a r Cc : ℝ) (G : Set (Rows n p)) (u v : Rows n p → ℝ)
    (ing : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), InnerIngredients ν x b (v x))
    (u_nonneg : ∀ x ∈ G, 0 ≤ u x) (u_le : ∀ x ∈ G, u x ≤ 1 / 4)
    (v_nonneg : ∀ x ∈ G, 0 ≤ v x) (gate : ∀ x ∈ G, u x + 2 * (v x + u x ^ 2) ≤ η / 2)
    (c_bdd : ∀ x (hx : x ∈ G), ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)),
      |(ing x hx b hb).shift| ≤ u x)
    (c_lip : ∀ x (hx : x ∈ G), ∀ b (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)),
      ∀ b' (hb' : b' ∈ Set.Icc (η / 2) (1 - η / 2)),
      |(ing x hx b hb).shift - (ing x hx b' hb').shift| ≤ u x * |b - b'|)
    (upper : DoubleWild.OuterLevelData P ν (fun x => a - (if h : x ∈ G ∧ a ∈ Set.Icc (η / 2)
        (1 - η / 2) then (ing x h.1 a h.2).shift else 0) + 2 * (v x + u x ^ 2)) a (Cc * r))
    (lower : DoubleWild.OuterLevelData P ν (fun x => a - (if h : x ∈ G ∧ a ∈ Set.Icc (η / 2)
        (1 - η / 2) then (ing x h.1 a h.2).shift else 0) - 2 * (v x + u x ^ 2)) a (Cc * r)) :
    DoubleWild.GatedInputs P ν η a r Cc G where
  c := fun x b => if h : x ∈ G ∧ b ∈ Set.Icc (η / 2) (1 - η / 2) then
    (ing x h.1 b h.2).shift else 0
  u := u
  v := v
  u_nonneg := u_nonneg
  u_le := u_le
  v_nonneg := v_nonneg
  gate := gate
  c_bdd := fun x hx b hb => by
    simp only [dif_pos (And.intro hx hb)]; exact c_bdd x hx b hb
  c_lip := fun x hx b hb b' hb' => by
    simp only [dif_pos (And.intro hx hb), dif_pos (And.intro hx hb')]
    exact c_lip x hx b hb b' hb'
  inner := fun x hx b hb => by
    simp only [dif_pos (And.intro hx hb)]; exact (ing x hx b hb).toLevel
  upper := upper
  lower := lower

open Classical in
/-- **Theorem 4.2 from the inner ingredients and the outer level data**, on the (W2) gate. -/
theorem thm42_of_ingredients {n p : ℕ} [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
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
    (upper : DoubleWild.OuterLevelData P ν (fun x => a - (if h : x ∈
        {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
        a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) +
        2 * (v x + u x ^ 2)) a (Cc * DoubleWild.rate2 n p))
    (lower : DoubleWild.OuterLevelData P ν (fun x => a - (if h : x ∈
        {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∧
        a ∈ Set.Icc (η / 2) (1 - η / 2) then (ing x h.1 a h.2).shift else 0) -
        2 * (v x + u x ^ 2)) a (Cc * DoubleWild.rate2 n p)) :
    |DoubleWild.doubleCoverage (n := n) P ν η a - a| ≤
      ((Wt * S2 + Wt' * Gm) / m₀ + 2 * Cc) * DoubleWild.rate2 n p :=
  DoubleWild.abs_e2_le_of_gatedInputs hη ha wt f wt' g fm fb gm g0 gb I hwt hwt' hWt hWt' hS hS0
    hG hG0 hm₀ (gatedInputsOf P ν η a (DoubleWild.rate2 n p) Cc _ u v ing u_nonneg u_le v_nonneg
      gate c_bdd c_lip upper lower)

end Section811
end OrdinaryWildThreeHalves
