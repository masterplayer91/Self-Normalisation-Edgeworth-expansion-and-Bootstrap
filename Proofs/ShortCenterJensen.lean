import ShortCenterTangent
/-! Jensen transfer of the clipped moment estimate under a measure-preserving
resampling of the selected block. The retained measure need not have mass one. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

theorem offset_moment (p D : ℕ) {q M : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i m : ℕ, 0 < n → i ≤ n → ∀ (P : RowLaw p) (L : ℝ),
      0 < L → (P:Measure (Vec p)).real (discard L) < 1 →
      standardRows P → momentBound P q M →
      let ν := (rawSample P n).restrict (manyBad L i)ᶜ
      MeasurePreserving (fun z : Rows n p × Rows m p =>
        offset P L i m z.1 + inject n (Smooth.block (boundedLaw P L) n z.2))
        (ν.prod (goodRows P L m)) (ν.map (samplePart i)) →
      Integrable (fun x => (1+‖(offset P L i m x).1‖)^D) ν ∧
      (∫ x, (1+‖(offset P L i m x).1‖)^D ∂ν) ≤ C := by
  obtain ⟨C,cn,hC⟩ := sample_moment p D q3 m0
  refine ⟨C,cn,?_⟩
  intro n i m np hi P L hl hd std mom ν law
  letI : IsProbabilityMeasure (boundedLaw P L) := (keepWeight_facts P L hd).2.2.2.1
  letI : IsProbabilityMeasure (goodRows P L m) := Measure.pi.instIsProbabilityMeasure _
  let Q := goodRows P L m
  let F := fun z : State p => (1 + ‖z.1‖)^D
  let Z := fun z : Rows n p × Rows m p =>
    offset P L i m z.1 + inject n (Smooth.block (boundedLaw P L) n z.2)
  have fm : Measurable F := by unfold F; fun_prop
  obtain ⟨si,sb⟩ := hC n np i hi P std mom
  have sm := sample_meas (p:=p) n i
  have mp : MeasurePreserving (samplePart i) ν (ν.map (samplePart i)) := ⟨sm,rfl⟩
  have mi : Integrable F (ν.map (samplePart i)) :=
    (mp.integrable_comp fm.aestronglyMeasurable).mp si.restrict
  have zi : Integrable (F ∘ Z) (ν.prod Q) :=
    (law.integrable_comp fm.aestronglyMeasurable).mpr mi
  have bound : (∫ z, F (Z z) ∂ν.prod Q) ≤ C := by
    have eq : (∫ z, F (Z z) ∂ν.prod Q) = ∫ u, F u ∂(ν.map (samplePart i)) := by
      rw [← law.map_eq,integral_map law.measurable.aemeasurable fm.aestronglyMeasurable]
    rw [eq,integral_map sm.aemeasurable fm.aestronglyMeasurable]
    apply le_trans _ sb
    exact setIntegral_le_integral si (ae_of_all _ (fun x => by positivity))
  have point : ∀ᵐ x ∂ν, F (offset P L i m x) ≤ ∫ y, F (Z (x,y)) ∂Q := by
    filter_upwards [((integrable_prod_iff zi.aestronglyMeasurable).mp zi).1] with x hx
    exact tangent_jensen D (offset P L i m x).1
      (fun y => (inject n (Smooth.block (boundedLaw P L) n y)).1)
      (centered_coord P hl hd n m) hx
  have ti := zi.integral_prod_left
  have oi : Integrable (fun x => F (offset P L i m x)) ν := by
    apply ti.mono' (fm.comp (offset_meas P L i m n)).aestronglyMeasurable
    filter_upwards [point] with x hx
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (by unfold F; positivity : 0 ≤ F (offset P L i m x))]
    exact hx
  refine ⟨oi,(integral_mono_ae oi ti point).trans ?_⟩
  rw [← integral_prod _ zi]
  exact bound

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.offset_moment
