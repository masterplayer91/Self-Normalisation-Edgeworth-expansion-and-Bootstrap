import Mathlib.Algebra.MvPolynomial.Basic
import Self_Normalized_Bootstrap
open MvPolynomial
noncomputable section
namespace SelfNormalized.FittedLevelJets

abbrev Jet := MvPolynomial Bool ℝ
def power (i j : ℕ) : Bool →₀ ℕ := Finsupp.single false i + Finsupp.single true j
def shift (i j : ℕ) (P : Jet) : Jet := monomial (power i j) 1 * P

private theorem power_le {i j k l : ℕ} : power i j ≤ power k l ↔ i ≤ k ∧ j ≤ l := by
  constructor
  · intro h
    exact ⟨by simpa [power] using h false, by simpa [power] using h true⟩
  · intro h t
    cases t <;> simp [power,h.1,h.2]

private theorem same (i j : ℕ) (A : Jet) : coeff (power i j) (shift i j A) = coeff 0 A := by
  simp [shift,coeff_monomial_mul']
private theorem other {i j k l : ℕ} (h : ¬ (k ≤ i ∧ l ≤ j)) (A : Jet) :
    coeff (power i j) (shift k l A)=0 := by
  simp [shift,coeff_monomial_mul',power_le,h]

/-- Two auxiliary row parameters mark the selected rows independently. The
quartic mark is additive and the square of the cubic mark has three terms.
The five multiplier polynomials are arbitrary jets of the fitted coefficients
and of the smooth rank response. They may depend on both parameters. -/
def fittedDifference (Q₁ Q₂ B₁₁ B₁₂ B₂₂ : Jet) : Jet :=
  shift 4 0 Q₁ + shift 0 4 Q₂ + shift 6 0 B₁₁ + shift 3 3 B₁₂ + shift 0 6 B₂₂

theorem surviving_coefficients (Q₁ Q₂ B₁₁ B₁₂ B₂₂ : Jet) :
    let D := fittedDifference Q₁ Q₂ B₁₁ B₁₂ B₂₂
    coeff (power 4 0) D = coeff 0 Q₁ ∧
    coeff (power 0 4) D = coeff 0 Q₂ ∧
    coeff (power 3 3) D = coeff 0 B₁₂ := by
  dsimp only
  simp only [fittedDifference, coeff_add]
  simp only [same, other (by decide : ¬(0 ≤ 4 ∧ 4 ≤ 0)),
    other (by decide : ¬(6 ≤ 4 ∧ 0 ≤ 0)), other (by decide : ¬(3 ≤ 4 ∧ 3 ≤ 0)),
    other (by decide : ¬(0 ≤ 4 ∧ 6 ≤ 0)),other (by decide : ¬(4 ≤ 0 ∧ 0 ≤ 4)),
    other (by decide : ¬(6 ≤ 0 ∧ 0 ≤ 4)), other (by decide : ¬(3 ≤ 0 ∧ 3 ≤ 4)),
    other (by decide : ¬(0 ≤ 0 ∧ 6 ≤ 4)),other (by decide : ¬(4 ≤ 3 ∧ 0 ≤ 3)),
    other (by decide : ¬(0 ≤ 3 ∧ 4 ≤ 3)),other (by decide : ¬(6 ≤ 3 ∧ 0 ≤ 3)),
    other (by decide : ¬(0 ≤ 3 ∧ 6 ≤ 3)),zero_add,add_zero,and_self]

/-- The cubic cross-contraction contains both orderings, also for a
nonsymmetric bilinear coefficient. -/
theorem bilinear_cube_mark {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E) (t u : ℝ) :
    B ((t^3) • x + (u^3) • y) ((t^3) • x + (u^3) • y) =
      t^6 * B x x + t^3*u^3*(B x y + B y x) + u^6 * B y y := by
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  <;> ring

end SelfNormalized.FittedLevelJets
#print axioms SelfNormalized.FittedLevelJets.surviving_coefficients
#print axioms SelfNormalized.FittedLevelJets.bilinear_cube_mark
