import SelfNormalized.Section822Theorem43
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

/-- A sixth-moment width for the two-run calculation. The sum of the
coordinate sixth powers dominates the sixth power of the row sup norm.
The deterministic term provides strict slack even at all-zero designs. -/
def sixthWidth (x : Rows n p) : ℝ :=
  1/(n:ℝ)^2 + (∑ i, ∑ j, (x i j)^6)/(n:ℝ)^3

theorem sixthWidth_pos [NeZero n] (x : Rows n p) : 0 < sixthWidth x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold sixthWidth
  positivity

theorem sixthWidth_measurable : Measurable (sixthWidth : Rows n p → ℝ) := by
  unfold sixthWidth
  fun_prop

theorem sixthWidth_mean [NeZero n] (P : RowLaw p) (M : ℝ) (hm : momentBound P 6 M) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    Integrable sixthWidth Q ∧ (∫ x, sixthWidth x ∂Q) ≤ (1+p*M)/(n:ℝ)^2 := by
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  letI : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  have h := expected_sixth_energy (NeZero.pos n) P M hm
  refine ⟨(integrable_const (μ:=Q) (1/(n:ℝ)^2)).add h.1, ?_⟩
  change (∫ x, sixthWidth x ∂Q) ≤ _
  unfold sixthWidth
  rw [integral_add (integrable_const _) h.1, integral_const, measureReal_univ_eq_one,
    one_smul, add_div]
  exact add_le_add le_rfl h.2

theorem sixthWidth_tail [NeZero n] (P : RowLaw p) (M : ℝ) (hm : momentBound P 6 M)
    {δ : ℝ} (dp : 0 < δ) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    Q.real {x | δ ≤ sixthWidth x} ≤ ((1+p*M)/δ)/(n:ℝ)^2 := by
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  have h := sixthWidth_mean (n:=n) P M hm
  have bound := (mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=sixthWidth)
    (ae_of_all _ fun x => (sixthWidth_pos x).le) h.1 δ).trans h.2
  dsimp only
  rw [div_right_comm, le_div_iff₀ dp, mul_comm]
  exact bound

end SelfNormalized.TwoRunBounds
end
