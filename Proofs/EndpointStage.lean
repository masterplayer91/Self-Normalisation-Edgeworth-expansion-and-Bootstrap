import EndpointNewton

/-! Hybrid experiment. There are j clipped rows and n-j Gaussian numerator
increments with deterministic unit contributions to the squared denominators.
Only the part of the path 0 ≤ j ≤ n enters the interpolation theorem. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open MeasureTheory ProbabilityTheory Specification Experiments RowCoefficient Real Finset
open scoped BigOperators

def hybrid {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (j : ℕ)
    (x : Rows n p) (z : Vec p) : Vec p :=
  fun l =>
    ((∑ i : Fin n, if i.val < j then x i l else 0) +
      √((n-j:ℕ):ℝ) * (∑ k, A l k * z k)) /
    √((∑ i : Fin n, if i.val < j then (x i l)^2 else 0) + ((n-j:ℕ):ℝ))

def stage {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (n j : ℕ) : ℝ :=
  ∫ x : Rows n p, (Measure.pi (fun _ : Fin p => gaussianReal 0 1)).real
    {z | hybrid A j x z ∈ B} ∂(Measure.pi fun _ : Fin n => (P : Measure (Vec p)))

theorem stage_zero {p n : ℕ} (hn : 0 < n)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) :
    stage P A B n 0 = gaussianBoundary A B 0 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq (x : Rows n p) (z : Vec p) :
      hybrid A 0 x z = (fun l => ∑ k, A l k * z k) := by
    funext l
    simp [hybrid, mul_div_cancel_left₀ _ (sqrt_pos_of_pos np).ne']
  letI : IsProbabilityMeasure (P : Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (P : Measure (Vec p)))) :=
    Measure.pi.instIsProbabilityMeasure _
  simp only [stage, eq, integral_const, measureReal_univ_eq_one, one_smul]
  simp [gaussianBoundary, Measure.real]

theorem stage_last {p n : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (rect : isRectangle B) :
    stage P A B n n = rectangleMass P n B := by
  classical
  let T : Rows n p → Vec p := fun x j => component x j
  have eq (x : Rows n p) (z : Vec p) : hybrid A n x z = T x := by
    funext l
    simp [hybrid, Fin.isLt, T, component, columnNorm]
  have mb : MeasurableSet B := by
    obtain ⟨I,h,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (h j).measurableSet
  have mt : Measurable T := by dsimp [T, component, columnNorm]; fun_prop
  have obs (x : Rows n p) : (Measure.pi (fun _ : Fin p => gaussianReal 0 1)).real
      {z | hybrid A n x z ∈ B} =
      (T ⁻¹' B).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : T x ∈ B <;> simp [eq, h, Set.indicator, Set.mem_preimage]
  unfold stage
  simp_rw [obs]
  rw [integral_indicator (mt mb), setIntegral_const, smul_eq_mul, mul_one]
  rfl

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.stage_zero
#print axioms SelfNormalized.FixedEndpoint.stage_last
