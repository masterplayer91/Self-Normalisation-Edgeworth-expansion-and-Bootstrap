import SelfNormalized.Section824RunProjected
import Mathlib.Data.Nat.Choose.Bounds
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

variable {Ω : Type*} {d : ℕ} {δ α C : ℝ}

/-- Summation of a fixed-order omission layer in the interpolation
formula. The sum is taken outside the absolute integrals. The weights
may depend on the omitted indices, on the original data and on the
interpolation parameter. -/
theorem omission_layer [NeZero n] (Y : Fin d → Ω → ℝ) (x : Fin n → Ω)
    (J K : Finset (Fin d)) (m l r j : ℕ) (small : j ≤ 4) (cn : 0 ≤ C)
    (good : PlaneRemainder Y x J K δ (C/(n:ℝ)^(r+j)) m l)
    (law : ν = runOneLaw ∨ ν = runTwoLaw) (ha : α ∈ Icc (0:ℝ) 1)
    (g : Finset (Fin n) → Plane J K → ℂ) (gc : ∀ D, D.card = j → Continuous (g D))
    (gb : ∀ D, D.card = j → ∀ z ∈ planeWindow J K n m α δ, ‖g D z‖ ≤ (n:ℝ)^l) :
    (∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ∫ z in planeWindow J K n m α δ, ‖g D z * planeTransform ν α Y x D J K z‖) ≤
        C/(n:ℝ)^r := by
  let I := (Finset.univ : Finset (Fin n)).powersetCard j
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have card : (I.card:ℝ) ≤ (n:ℝ)^j := by
    unfold I
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n j
  have term (D : Finset (Fin n)) (h : D ∈ I) :
      (∫ z in planeWindow J K n m α δ, ‖g D z * planeTransform ν α Y x D J K z‖) ≤
        C/(n:ℝ)^(r+j) := by
    have eq := (Finset.mem_powersetCard.mp h).2
    exact (good ν law α ha D (eq.trans_le small) (g D) (gc D eq) (gb D eq)).2
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ C/(n:ℝ)^(r+j))).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

#print axioms omission_layer

end SelfNormalized.TwoRunBounds
end
