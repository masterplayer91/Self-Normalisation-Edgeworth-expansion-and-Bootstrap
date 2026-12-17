import Bridge

/-! Exact coupling of the clipped and original sampling experiments. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open MeasureTheory Specification Experiments OperatorCylinder CutProjection RowCoefficient
open scoped BigOperators

theorem row_eval {p n : ℕ} (P : RowLaw p) (i : Fin n) :
    MeasurePreserving (fun x : Rows n p => x i)
      (Measure.pi fun _ : Fin n => (P : Measure (Vec p))) (P : Measure (Vec p)) := by
  constructor
  · exact measurable_pi_apply i
  · ext S hS
    rw [Measure.map_apply (measurable_pi_apply i) hS]
    change (Measure.pi (fun _ : Fin n => (P : Measure (Vec p))))
      ((Function.eval i : Rows n p → Vec p) ⁻¹' S) = (P : Measure (Vec p)) S
    rw [← Set.univ_pi_update_univ, Measure.pi_pi]
    have hfun (j : Fin n) : (P : Measure (Vec p))
        (Function.update (fun _ : Fin n => Set.univ) i S j) =
        if j=i then (P : Measure (Vec p)) S else 1 := by
      by_cases h : j=i <;> simp [h, Function.update]
    simp only [hfun, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- The exceptional set is a union over rows and coordinates. No independence
between coordinates, anti-concentration or lower bound on column norms is used. -/
theorem clip_rectangle {p : ℕ} (n : ℕ) (P : RowLaw p)
    {q M τ : ℝ} (hq : 0 ≤ q) (ht : 0 < τ) (hm : momentBound P q M)
    {B : Set (Vec p)} (rect : isRectangle B) :
    |rectangleMass P n B - rectangleMass (clippedLaw P τ) n B| ≤
      (p : ℝ) * M * ((n : ℝ) * τ ^ (-q)) := by
  let μ := Measure.pi fun _ : Fin n => (P : Measure (Vec p))
  let ν := Measure.pi fun _ : Fin n => (clippedLaw P τ : Measure (Vec p))
  let f : Rows n p → Rows n p := fun x i => cutVec τ (x i)
  let T : Rows n p → Vec p := fun x j => component x j
  let S := ⋃ j ∈ (Finset.univ : Finset (Fin p)), {x : Vec p | τ < |x j|}
  let U := ⋃ i ∈ (Finset.univ : Finset (Fin n)), {x : Rows n p | x i ∈ S}
  have mb : MeasurableSet B := by
    obtain ⟨I,h,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (h j).measurableSet
  have mt : Measurable T := by dsimp [T, component, columnNorm]; fun_prop
  have mf : Measurable (cutVec (p:=p) τ) := by
    apply measurable_pi_lambda; intro i
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply i)
  have law : MeasurePreserving f μ ν := by
    apply measurePreserving_pi; intro i; exact ⟨mf, rfl⟩
  have ms : MeasurableSet S := by
    apply MeasurableSet.iUnion; intro j
    apply MeasurableSet.iUnion; intro _
    exact measurableSet_lt measurable_const (measurable_pi_apply j).abs
  have hu : μ.real U ≤ (p : ℝ) * M * ((n : ℝ) * τ ^ (-q)) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ = ∑ _i : Fin n, (P : Measure (Vec p)).real S := by
        apply Finset.sum_congr rfl
        intro i _
        exact (row_eval P i).measureReal_preimage ms.nullMeasurableSet
      _ ≤ ∑ _i : Fin n, ((Finset.univ : Finset (Fin p)).card : ℝ) * (M / τ ^ q) :=
        Finset.sum_le_sum fun _ _ => projection_deletion P Finset.univ hm hq ht
      _ = _ := by simp [Real.rpow_neg ht.le, div_eq_mul_inv]; ring
  have same (x : Rows n p) (hx : x ∉ U) : f x = x := by
    funext i j
    have h : |x i j| ≤ τ := by
      by_contra! he
      exact hx <| Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i,
        Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, he⟩⟩
    exact if_pos h
  change |μ.real (T ⁻¹' B) - ν.real (T ⁻¹' B)| ≤ _
  rw [← law.measureReal_preimage (mt mb).nullMeasurableSet]
  have a : T ⁻¹' B ⊆ (f ⁻¹' (T ⁻¹' B)) ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inr h
    · exact Or.inl (show T (f x) ∈ B by rw [same x h]; exact hx)
  have b : f ⁻¹' (T ⁻¹' B) ⊆ (T ⁻¹' B) ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inr h
    · change T (f x) ∈ B at hx
      rw [same x h] at hx
      exact Or.inl hx
  apply le_trans _ hu
  have x := (measureReal_mono (μ:=μ) a).trans (measureReal_union_le _ _)
  have y := (measureReal_mono (μ:=μ) b).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith only [x,y]

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.clip_rectangle
