import DoubleDrawBound
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

attribute [local instance] drawInst

lemma projection {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (i : Fin n) :
    MeasurePreserving (fun x : Fin n → E => x i) (Measure.pi fun _ : Fin n => μ) μ := by
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have eq : (fun x : Fin n → E => x i) ⁻¹' s =
      Set.univ.pi (fun k => if k=i then s else Set.univ) := by
    ext x
    constructor
    · intro h
      apply mem_univ_pi.mpr
      intro k
      split
      · subst k; exact h
      · exact mem_univ _
    · intro h
      simpa using mem_univ_pi.mp h i
  rw [eq,Measure.pi_pi,Finset.prod_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma pull_real {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [IsFiniteMeasure ν] {F : U → V}
    (h : MeasurePreserving F μ ν) (B : Set V) :
    μ.real (F ⁻¹' B) ≤ ν.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h.measure_preimage_le B)

lemma union_price {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (B : ι → Set Ω) {d : ℝ} (h : ∀ i, μ.real (B i) ≤ d) :
    μ.real (⋃ i, B i) ≤ (Fintype.card ι : ℝ)*d := by
  apply (measureReal_iUnion_fintype_le B).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

variable {Ω : Type} [MeasurableSpace Ω]
lemma two_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Set (Two Ω n)) (mb : MeasurableSet B)
    (C : Ω → ℝ) (hc : Integrable C μ)
    (h : ∀ x, avg (fun f : Pick n => avg (fun g : Pick n =>
        if ((x,f),g) ∈ B then (1:ℝ) else 0)) ≤ C x) :
    (two μ n).real B ≤ ∫ x, C x ∂μ := by
  let T := B.indicator (fun _ => (1:ℝ))
  have it : Integrable T (two μ n) := (integrable_const _).indicator mb
  rw [← integral_indicator_one mb]
  change (∫ w, T w ∂two μ n) ≤ _
  rw [integral_prod T it,integral_prod _ it.integral_prod_left]
  apply integral_mono it.integral_prod_left.integral_prod_left hc
  intro x
  simp only [integral_resampling_eq_avg]
  exact h x

lemma dev_meas (u : Ω → Fin n → ℝ) (hu : Measurable u) (b : ℝ) :
    MeasurableSet {w : Two Ω n | deviation b (u w.1.1) w.1.2 w.2} := by
  rw [show {w : Two Ω n | deviation b (u w.1.1) w.1.2 w.2} =
    {w : Two Ω n | b < ∑ i, u w.1.1 i} ∪
    ({w : Two Ω n | b < ∑ i, u w.1.1 (w.1.2 i)} ∪
     {w : Two Ω n | b < ∑ i, u w.1.1 (w.1.2 (w.2 i))}) by rfl]
  apply MeasurableSet.union _ (MeasurableSet.union _ _)
  all_goals
    apply measurableSet_lt measurable_const
    apply Finset.measurable_sum
    intro i _
    apply measurable_from_prod_countable
    intro g
    apply measurable_from_prod_countable
    intro f
    dsimp only
    fun_prop

lemma deviation_measure (hn : 0<n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Set Ω) (ma : MeasurableSet a) (u : Ω → Fin n → ℝ) (hu : Measurable u)
    (b : ℝ) (h : ∀ x ∈ a, ∀ i, |u x i| ≤ 1/16)
    (C : Ω → ℝ) (hc : Integrable C μ) (nn : ∀ x, 0 ≤ C x)
    (bd : ∀ x ∈ a, ∏ i, cost (u x i) ≤ C x) :
    (two μ n).real {w | w.1.1 ∈ a ∧ deviation b (u w.1.1) w.1.2 w.2} ≤
      3 * exp (-b) * ∫ x, C x ∂μ := by
  rw [←integral_const_mul]
  refine two_bound μ _ ((measurable_fst.fst ma).inter (dev_meas u hu b))
    _ (hc.const_mul _) ?_
  intro x
  by_cases hx : x ∈ a
  · simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,hx,true_and]
    exact (finite_deviation hn b (u x) (h x hx)).trans
      (mul_le_mul_of_nonneg_left (bd x hx) (by positivity))
  · simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,hx,false_and,if_false,avg_const hn]
    exact mul_nonneg (by positivity) (nn x)
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.deviation_measure
