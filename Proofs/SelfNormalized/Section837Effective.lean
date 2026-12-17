import SelfNormalized.Section837Response
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitStd fitFactor fitDual)
open EvenFit.One (fullCDF gramResponse)
open EvenFit.One.Trilinear (cubicResponse centeredCDF)
open EvenFit.One.Refit
open WildOrthantGeometry (orthant)
variable {s β : ℝ}
open EvenFit (Table outer affinePartial affineLayer)
open EvenFit.One.Trilinear (Cubic cubicLayer tensor monomial)
open scoped BigOperators

theorem cube_rescale (a : ℝ) (v : Fin p → ℝ) :
    w.forms.cube (fun j => v j / a) = w.forms.cube v / a^3 := by
  simp only [Forms.cube,Weights.forms,applySum,sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem effective_match (hl : 0 < l) (β : ℝ) (s : ℝ) (x : Rows n p)
    (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ) :
    ResponseMatch (responseWeights n P F s l) P F x x s l
      (β * responseScale n P F s l) β := by
  intro i
  constructor
  · rw [response_quad n P F s l hl,markQuad]
    ring
  · rw [cubic_contract, response_cube n P F s l hl, cube_rescale,markCube,
      Real.sqrt_div hl.le]
    have hn : (√(n:ℝ))^3 = (n:ℝ)*√(n:ℝ) := by
      rw [pow_succ,sq_sqrt (Nat.cast_nonneg _)]
    rw [hn]
    ring

theorem actual_displacement (hl : 0 < l) (v : Fin n → ℝ) :
    β * (centeredCDF P F x v s - fullCDF P F x s) =
    impulse (responseWeights n P F s l) l (β * responseScale n P F s l) x v :=
  displacement_eq _ (effective_match hl β s x P F) v

theorem actual_tangent (hl : 0 < l) (t β s : ℝ) (z : Fin p → ℝ) (J : Finset (Fin p)) :
    actual P F (ordered J) x t s β ν (shifted J t z) =
    (Base.sample ν n).real
      (tangentSet x (impulse (responseWeights n P F s l) l
        (β * responseScale n P F s l) x) t z J) :=
  actual_eq _ (effective_match hl β s x P F) t z J ν

theorem both_tangents (hl : 0 < l) (t₀ t₁ β s : ℝ)
    (z₀ z₁ : Fin p → ℝ) (J : Finset (Fin p)) :
    let f := impulse (responseWeights n P F s l) l (β * responseScale n P F s l) x
    actual P F (ordered J) x t₀ s β ν (shifted J t₀ z₀) =
      (Base.sample ν n).real (tangentSet x f t₀ z₀ J) ∧
    actual P F (ordered J) x t₁ s β ν (shifted J t₁ z₁) =
      (Base.sample ν n).real (tangentSet x f t₁ z₁ J) :=
  ⟨actual_tangent hl _ _ _ _ _, actual_tangent hl _ _ _ _ _⟩

#print axioms actual_displacement
#print axioms both_tangents
end OrdinaryWildThreeHalves.Calibration.Endpoints
