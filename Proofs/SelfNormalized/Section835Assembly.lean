import SelfNormalized.Section835Actual
import SelfNormalized.Section835Twice
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p} {I : Finset (Fin p)}
variable {l e a b v : ℝ} {P : (Fin n → ℝ) → ℝ} {z : Fin p → ℝ}

/-- The cost uses the reference sample in both trials. The multiplier
exceptions for all coordinates are included just once. -/
def retained_trial [NeZero n] (wt : boundedWeights ν B) (dp : 0 < D)
    (fit : y = x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y = draw x w)
    (dc : discardCost ν I y l ≤ b) (ap : 0 < a) (ta : |t| ≤ a)
    (E : Set (Fin n → ℝ)) {e₀ e₁ q : ℝ}
    (bad : (sample ν n).real E ≤ e₀)
    (shift : ∀ w ∉ E, l + P w ≤ t ∧ |P w| ≤ q)
    (near : ∀ j ∈ I, scatterRisk x y D B j < D^2)
    (width : ∀ j ∈ I, a^2*scatterRisk x y D B j + D^2*q^2 < D^2*(a*z j))
    (budget : e₀+p*(2*exp (-9*D))+b ≤ e₁)
    (lower : Cells (sample ν n) (pattern y P t I (-z)) v (e-e₁))
    (upper : Cells (sample ν n) (pattern y P t I z) v (e-e₁)) :
    Trial ν y P t v e := by
  let U := E ∪ scatterBad D B y
  have sc (w) (hw : w ∉ U) (j : Fin p) :=
    twice_bound (x:=x) j dp fit (show w ∉ scatterBad D B y from fun a => hw (Or.inr a))
  have sh (w) (hw : w ∉ U) := shift w (fun a => hw (Or.inl a))
  refine ⟨I,z,U,a,ap,ta,l,fun w hw => (sh w hw).1,?_,?_,
    fun j => (sample ν n).real {w | l < component (draw y w) j},fun j _ => le_rfl,
    e₁,?_,lower,upper⟩
  · intro w hw j hj
    have d : (squares y w j-1)^2 < 1 :=
      lt_of_mul_lt_mul_left (by simpa using (sc w hw j).trans_lt (near j hj)) (sq_nonneg D)
    nlinarith only [d,sq_nonneg (squares y w j)]
  · intro w hw j hj
    have h := pow_le_pow_left₀ (abs_nonneg _) (sh w hw).2 2
    rw [sq_abs] at h
    have ht := (add_le_add (mul_le_mul_of_nonneg_left (sc w hw j) (sq_nonneg a))
      (mul_le_mul_of_nonneg_left h (sq_nonneg D))).trans_lt (width j hj)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [ht]
  · have ex : (sample ν n).real U ≤ e₀+p*(2*exp (-9*D)) :=
      (measureReal_union_le ..).trans (add_le_add bad (scatter_all wt dp y))
    exact (add_le_add ex dc).trans budget

#print axioms retained_trial
end OrdinaryWildThreeHalves.Calibration.Endpoints
