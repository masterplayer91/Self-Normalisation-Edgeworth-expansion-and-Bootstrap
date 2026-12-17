import Self_Normalized_Bootstrap

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.TwoTermProducts
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.Student

private def flatten (n p : ℕ) : (Fin n → Fin p → ℝ) ≃ᵐ (Fin n × Fin p → ℝ) :=
  { toFun := fun x q => x q.1 q.2
    invFun := fun y i j => y (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    measurable_toFun := by change Measurable (fun x : Fin n → Fin p → ℝ => fun q : Fin n × Fin p => x q.1 q.2); fun_prop
    measurable_invFun := by change Measurable (fun y : Fin n × Fin p → ℝ => fun i j => y (i,j)); fun_prop }

private theorem flatten_law {n p : ℕ} (μ : Fin n × Fin p → Measure ℝ)
    [∀ q, IsProbabilityMeasure (μ q)] : MeasurePreserving (flatten n p)
    (Measure.pi fun i : Fin n => Measure.pi fun j : Fin p => μ (i,j)) (Measure.pi μ) := by
  refine ⟨(flatten n p).measurable,(Measure.pi_eq (fun S hS => ?_)).symm⟩
  rw [Measure.map_apply (flatten n p).measurable (MeasurableSet.univ_pi hS)]
  have E : flatten n p ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun i : Fin n =>
      Set.univ.pi (fun j : Fin p => S (i,j))) := by
    ext x; simp only [Set.mem_preimage,Set.mem_univ_pi,flatten,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
    exact ⟨fun h i j => h (i,j), fun h q=>h q.1 q.2⟩
  rw [E,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

/-- The independent-column representation allows each coordinate to have its own law. -/
theorem heterogeneous_transpose {n p : ℕ} (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun x : Rows n p => fun j i => x i j)
      (Measure.pi fun _ : Fin n => Measure.pi μ)
      (Measure.pi fun j : Fin p => Measure.pi fun _ : Fin n => μ j) := by
  have sw := measurePreserving_piCongrLeft (fun q : Fin p × Fin n => μ q.1)
      (Equiv.prodComm (Fin n) (Fin p))
  exact ((flatten_law (fun q : Fin p × Fin n => μ q.1)).symm).comp
    (sw.comp (flatten_law (fun q : Fin n × Fin p => μ q.2)))

def scalarMass (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin n => μ)).real (selfRoot ⁻¹' B)

/-- Exact target factorization, also for distinct marginals, endpoint conventions and zero denominators. -/
theorem original_mass {n p : ℕ} (P : RowLaw p) (μ : Fin p → Measure ℝ) [∀j, IsProbabilityMeasure (μ j)]
    (pop : (P : Measure (Vec p)) = Measure.pi μ) (B : Fin p → Set ℝ) (hm : ∀j, MeasurableSet (B j)) :
    rectangleMass P n (univ.pi B) = ∏ j, scalarMass n (μ j) (B j) := by
  let C := Set.univ.pi fun j : Fin p => selfRoot (n:=n) ⁻¹' B j
  have hT : Measurable (selfRoot (n:=n)) := by unfold selfRoot total sumsq;fun_prop
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun j => hT (hm j)
  have tr := (heterogeneous_transpose (n:=n) μ).measure_preimage hC.nullMeasurableSet
  have ev : {x : Rows n p | (fun j => component x j) ∈ univ.pi B} =
      (fun x : Rows n p => fun j i => x i j) ⁻¹' C := by
    ext x; simp only [Set.mem_setOf_eq,Set.mem_univ_pi,Set.mem_preimage,C];rfl
  unfold rectangleMass;rw [pop,ev,tr];simp [C,Measure.pi_pi,ENNReal.toReal_prod,scalarMass,measureReal_def]

private theorem list_prod {p : ℕ} (f : Fin p → ℝ) :
    RectangleProduct.product f (List.ofFn id) = ∏ j, f j := by
  simp [RectangleProduct.product,List.map_ofFn,Fin.prod_ofFn]

/-- Reconstruction of the product law from scalar interval errors without a linear factor in p.
The signed term is the first differential of the product, evaluated at scalar corrections c. -/
theorem independent_two_term_error {n p : ℕ} (P : RowLaw p) (μ : Fin p → Measure ℝ)
    [∀j, IsProbabilityMeasure (μ j)] (pop : (P : Measure (Vec p)) = Measure.pi μ)
    (B : Fin p → Set ℝ) (hm : ∀j, MeasurableSet (B j)) (g c : Fin p → ℝ)
    (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1)
    (he : ∀ j, |scalarMass n (μ j) (B j) - g j| ≤ (1-g j)/2) :
    let e := fun j => scalarMass n (μ j) (B j)-g j
    let J : List (Fin p) := List.ofFn id
    let S := RectangleProduct.total (fun j => 1-g j) J
    |rectangleMass P n (univ.pi B) - (∏ j, g j) - RectangleProduct.linear g c J| ≤
      exp (1-S)*RectangleProduct.total (fun j => |e j-c j|) J +
      exp (1-S/2)*(RectangleProduct.total (fun j => |e j|) J)^2/2 := by
  intro e J S
  have t := RectangleProduct.rectangle_product_error g e c J hg0 hg1 he
  dsimp only [J] at t
  rw [list_prod,list_prod] at t
  rw [original_mass P μ pop B hm]
  simpa only [e,add_sub_cancel] using t

/-- Vanishing scalar skewness allows first-difference reconstruction, without the quadratic term. -/
theorem independent_zero_error {n p : ℕ} (P : RowLaw p) (μ : Fin p → Measure ℝ)
    [∀j, IsProbabilityMeasure (μ j)] (pop : (P : Measure (Vec p)) = Measure.pi μ)
    (B : Fin p → Set ℝ) (hm : ∀j, MeasurableSet (B j)) (g : Fin p → ℝ)
    (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1)
    (he : ∀ j, |scalarMass n (μ j) (B j) - g j| ≤ (1-g j)/2) :
    let e := fun j => scalarMass n (μ j) (B j)-g j
    let J : List (Fin p) := List.ofFn id
    let S := RectangleProduct.total (fun j => 1-g j) J
    |rectangleMass P n (univ.pi B) - (∏ j, g j)| ≤
      exp ((1-S)/2)*RectangleProduct.total (fun j => |e j|) J := by
  intro e J S
  have t := RectangleProduct.rectangle_product_first_error g e J hg0 hg1 he
  dsimp only [J] at t
  rw [list_prod,list_prod] at t
  rw [original_mass P μ pop B hm]
  simpa only [e,add_sub_cancel] using t

end SelfNormalized.TwoTermProducts
end
