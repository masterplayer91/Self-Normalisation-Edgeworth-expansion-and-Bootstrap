import SelfNormalized.Section835Three
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {y : Rows n p} {I J : Finset (Fin p)}
variable {P : (Fin n → ℝ) → ℝ} {z : Fin p → ℝ}

def tangentSet (y : Rows n p) (P : (Fin n → ℝ) → ℝ) (t : ℝ)
    (z : Fin p → ℝ) (J : Finset (Fin p)) :=
  {w | ∀ j ∈ J, t+z j ≤ lines y w j - t/2*(squares y w j-1)+P w}

theorem tangent_exact (j : J ⊆ I) :
    {w | J ⊆ pattern y P t I z w} = tangentSet y P t z J := by
  ext w
  change (J ⊆ I.filter _) ↔ _
  simp only [tangentSet,Set.mem_setOf_eq,subset_iff,mem_filter]
  constructor
  · intro a i h;exact (a h).2
  intro a i hi;exact ⟨j hi,a i hi⟩

theorem tangent_absent (j : Fin p) (h : j ∈ Iᶜ) :
    {w | j ∈ pattern y P t I z w} = ∅ :=
  by ext; simp [pattern,mem_compl.mp h]

theorem tangent_meas (y : Rows n p) (t : ℝ) (I : Finset (Fin p)) (z : Fin p → ℝ)
    (pm : Measurable P) (J : Finset (Fin p)) :
    MeasurableSet ((pattern y P t I z) ⁻¹' {J}) := by
  have hit (j : Fin p) : MeasurableSet {w | j ∈ pattern y P t I z w} := by
    unfold pattern
    simp only [mem_filter]
    by_cases h : j ∈ I
    · simp only [h,true_and]
      apply measurableSet_le measurable_const
      unfold lines squares draw weighted
      fun_prop
    simp [h]
  have fix (j : Fin p) : MeasurableSet {w | j ∈ pattern y P t I z w ↔ j ∈ J} := by
    by_cases h : j ∈ J
    · simpa only [h,iff_true] using hit j
    simp only [h,iff_false]
    exact (hit j).compl
  have eq : ((pattern y P t I z) ⁻¹' {J}) =
      ⋂ j, {w | j ∈ pattern y P t I z w ↔ j ∈ J} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq]
    exact Finset.ext_iff
  rw [eq]
  exact MeasurableSet.iInter fix

#print axioms tangent_meas
end OrdinaryWildThreeHalves.Calibration.Endpoints
