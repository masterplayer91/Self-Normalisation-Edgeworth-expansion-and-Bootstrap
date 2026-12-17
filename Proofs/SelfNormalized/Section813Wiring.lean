/-
  Wiring into `DoubleWild.SignedInputs`: the gate of Step 3 is the (W2) width event
  `{W2Width < m₀}`, whose failure probability `gate_fail_W2_rate` bounds by `C·D²/n`. The
  remaining inputs, stated on the gate, are collected in `GatedInputs`; with them,
  `abs_e2_le_of_gatedInputs` gives `|e₂⁺(a)| ≤ ((Wt S₂ + Wt' G)/m₀ + 2 C_c) · D²/n`.
-/
import SelfNormalized.Section813Width

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace DoubleWild

variable {n p : ℕ}

/-- `SignedInputs` with the gate fixed in advance and its failure bound left out. -/
structure GatedInputs [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (η a r Cc : ℝ) (G : Set (Rows n p)) where
  c : Rows n p → ℝ → ℝ
  u : Rows n p → ℝ
  v : Rows n p → ℝ
  u_nonneg : ∀ x ∈ G, 0 ≤ u x
  u_le : ∀ x ∈ G, u x ≤ 1 / 4
  v_nonneg : ∀ x ∈ G, 0 ≤ v x
  gate : ∀ x ∈ G, u x + 2 * (v x + u x ^ 2) ≤ η / 2
  c_bdd : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), |c x b| ≤ u x
  c_lip : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), ∀ b' ∈ Set.Icc (η / 2) (1 - η / 2),
    |c x b - c x b'| ≤ u x * |b - b'|
  inner : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), InnerLevelData ν x b (b + c x b) (v x)
  upper : OuterLevelData P ν (fun x => a - c x a + 2 * (v x + u x ^ 2)) a (Cc * r)
  lower : OuterLevelData P ν (fun x => a - c x a - 2 * (v x + u x ^ 2)) a (Cc * r)

def GatedInputs.toSignedInputs [NeZero p] {P : ProbabilityMeasure (Vec p)} {ν : ProbabilityMeasure ℝ}
    {η a r Cc Cg : ℝ} {G : Set (Rows n p)} (I : GatedInputs P ν η a r Cc G)
    (hfail : (sample P n).real Gᶜ ≤ Cg * r) : SignedInputs (n := n) P ν η a r Cg Cc :=
  { G := G, c := I.c, u := I.u, v := I.v, u_nonneg := I.u_nonneg, u_le := I.u_le,
    v_nonneg := I.v_nonneg, gate := I.gate, c_bdd := I.c_bdd, c_lip := I.c_lip, inner := I.inner,
    gate_fail := hfail, upper := I.upper, lower := I.lower }

/-- **Theorem 4.2 on the (W2) gate.** The gate-failure term is discharged by
`gate_fail_W2_rate` (Lemma 8.13.1 / item 5); the other inputs are those of `GatedInputs`. -/
theorem abs_e2_le_of_gatedInputs [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a Cc : ℝ} (hη : 0 < η) (ha : a ∈ Set.Icc η (1 - η))
    {m m' : ℕ} {V Gs : ℝ} (wt : Fin m → ℝ) (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ)
    (g : Fin m' → Vec p → ℝ) (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
    (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)
    (I : Finset (Fin n)) {Wt Wt' G S2 m₀ : ℝ}
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) (hm₀ : 0 < m₀)
    (J : GatedInputs P ν η a (rate2 n p) Cc
      {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}) :
    |doubleCoverage (n := n) P ν η a - a| ≤ ((Wt * S2 + Wt' * G) / m₀ + 2 * Cc) * rate2 n p := by
  have hfail := Section813.gate_fail_W2_rate P wt f wt' g fm fb gm g0 gb I hwt hwt' hWt hWt'
    hS hS0 hG hG0 hm₀
  exact abs_e2_le_of_signedInputs hη ha (J.toSignedInputs (Cg := (Wt * S2 + Wt' * G) / m₀) hfail)

end DoubleWild
end OrdinaryWildThreeHalves
