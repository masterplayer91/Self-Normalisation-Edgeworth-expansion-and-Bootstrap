import SelfNormalized.Section833Design
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


theorem empirical_error [NeZero n] {f g w : α → ℝ} (x : Fin n → α)
    (h : ∀ y, |f y - g y| ≤ w y) : |empirical f x - empirical g x| ≤ empirical w x := by
  unfold empirical
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),←sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => h (x i))) (Nat.cast_nonneg _)

namespace Forms
variable (F : Forms ι α) {L : α → ℝ} [IsProbabilityMeasure μ]

/-- A scalar polynomial part of the refitted expansion at a fixed level.
The same sample is used throughout. Take m x equal to the sample mean
when the coordinate maps and the projection are linear. -/
theorem fixed_level [NeZero n] (mh : F.Marginal μ M) (mn : 0 ≤ M)
    (p : Projection μ L M) (li : Integrable L μ) (lz : (∫ v, L v ∂μ) = 0)
    (τ : ℝ) (dn : 0 ≤ D) :
    let d := √(D/(n:ℝ))
    let H := scoreFn μ τ d F.quad F.cube F.envelope L
    let m₀ := ∫ v, population F.quad F.cube L H d v ∂μ
    HasScore μ H ((factor τ)^2*(4*(6*M+M))) ∧
    Integrable (population F.quad F.cube L H d) μ ∧
    ∃ E : Set (Fin n → α), (Measure.pi (fun _ : Fin n => μ)).real E ≤ (6*M+M)*(D^2/n) ∧
      ∀ x ∉ E, ∀ m : α,
        |D*empirical (F.fitted L τ d m) x - D*(empirical H x+m₀)| ≤
          charge (6*M) M τ*(D^2/n) + D*empirical (F.width L τ d m) x := by
  intro d H m₀
  obtain ⟨s,j,b,bh,E,e,h⟩ :=
    (F.model mh mn).matching (n:=n) p li lz τ dn
  refine ⟨s,j,E,e,?_⟩
  intro x hx m
  let U := D*empirical (raw τ d F.quad F.cube L) x
  let S := D*(empirical H x+m₀)
  have u : U = S+b := h x hx
  have a : |U-S| ≤ charge (6*M) M τ*(D^2/n) := by
    rw [u,add_sub_cancel_left]
    exact bh
  have j' := empirical_error x (F.fitted_bound L τ d m)
  have r : |D*empirical (F.fitted L τ d m) x-U| ≤ D*empirical (F.width L τ d m) x := by
    unfold U
    rw [←mul_sub,abs_mul,abs_of_nonneg dn]
    exact mul_le_mul_of_nonneg_left j' dn
  refine (abs_sub_le _ U S).trans ?_
  rw [add_comm]
  exact add_le_add a r
#print axioms fixed_level
end Forms

end OrdinaryWildThreeHalves.Calibration
