import MixSplitAtom
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {n m i : ℕ} {L : ℝ}
open scoped Classical ENNReal

theorem retained_cells_eq (p : ℕ) (L : ℝ) (hi : i ≤ n) :
    ∃ J : Finset (Finset (Fin n)), (manyBad (n:=n) (p:=p) L i)ᶜ =
      ⋃ T ∈ J, cell L T ∧ ∀ T ∈ J, ∃ x : Rows n p, x ∈ cell L T ∧ x ∉ manyBad L i := by
  let J := univ.filter fun T => ∃ x : Rows n p, x ∈ cell L T ∧ x ∉ manyBad L i
  refine ⟨J,?_,fun T ht => (mem_filter.mp ht).2⟩
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    have h := (mem_cell L x (labels L x)).mpr rfl
    exact ⟨_, Set.mem_iUnion.mpr ⟨show labels L x ∈ J from
      mem_filter.mpr ⟨mem_univ _,x,h,hx⟩,h⟩⟩
  rintro ⟨T,h⟩
  obtain ⟨t,hx⟩ := Set.mem_iUnion.mp h
  obtain ⟨y,hy,hgood⟩ := (mem_filter.mp t).2
  have a := active_count L x hi
  have b := active_count L y hi
  rw [(mem_cell _ _ _).mp hx] at a
  rw [(mem_cell _ _ _).mp hy] at b
  have e : badCount L i x = badCount L i y := by linarith
  simpa [manyBad,e] using hgood

theorem split_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → Rows n p) (mg : Measurable g) {S : Set α} (sm : MeasurableSet S)
    (J : Finset (Finset (Fin n))) (L : ℝ) :
    μ (S ∩ g ⁻¹' (⋃ T ∈ J, cell L T)) =
    ∑ T ∈ J, μ (S ∩ g ⁻¹' cell L T) := by
  simp only [Set.preimage_iUnion, Set.inter_iUnion]
  apply measure_biUnion_finset
  · intro T _ U _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact ne (((mem_cell L (g x) T).mp hx.2).symm.trans ((mem_cell L (g x) U).mp hy.2))
  · intro T _
    exact sm.inter (mg (cell_meas _ _ _))

theorem offset_law (P : RowLaw p) (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (hi : i ≤ n) (ht : L ≤ √(n:ℝ))
    (hc : ∀ x : Rows n p, x ∉ manyBad L i → m ≤ (active i (labels L x)).card) :
    MeasurePreserving (fun z : Rows n p × Rows m p => offset P L i m z.1 +
      inject n (Smooth.block (boundedLaw P L) n z.2))
      (((rawSample P n).restrict (manyBad L i)ᶜ).prod (goodRows P L m))
      (((rawSample P n).restrict (manyBad L i)ᶜ).map (samplePart i)) := by
  letI : IsProbabilityMeasure (boundedLaw P L) := (keepWeight_facts P L prob).2.2.2.1
  letI : IsProbabilityMeasure (goodRows P L m) := Measure.pi.instIsProbabilityMeasure _
  let μ := rawSample P n
  let ν := goodRows P L m
  let F := join P L i n m
  let G := samplePart (n:=n) (p:=p) i
  let E := (manyBad (p:=p) (n:=n) L i)ᶜ
  have mf : Measurable F := join_meas _ _ _ _ _
  have mg : Measurable G := sample_meas n i
  have a (T : Set (Rows n p)) : T ×ˢ (Set.univ : Set (Rows m p)) =
      Prod.fst ⁻¹' T := by ext z; simp
  have b (T : Set (Rows n p)) : T = id ⁻¹' T := rfl
  refine ⟨mf,?_⟩
  change ((μ.restrict E).prod ν).map F = (μ.restrict E).map G
  ext U hu
  obtain ⟨J,ej,hj⟩ := retained_cells_eq p L hi
  have eq : E = ⋃ T ∈ J, cell L T := ej
  have l (T : Set (Rows n p)) : ((μ.restrict T).prod ν).map F U =
      (μ.prod ν) ((F ⁻¹' U) ∩ Prod.fst ⁻¹' T) := by
    rw [Measure.map_apply mf hu,Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_apply (mf hu),a]
  have r (T : Set (Rows n p)) : (μ.restrict T).map G U =
      μ ((G ⁻¹' U) ∩ id ⁻¹' T) := by
    rw [Measure.map_apply mg hu,Measure.restrict_apply (mg hu)]
    rfl
  rw [l,r,eq,split_measure _ Prod.fst measurable_fst (mf hu),
    split_measure _ id measurable_id (mg hu)]
  apply sum_congr rfl
  intro T ht'
  obtain ⟨x,hx,xok⟩ := hj T ht'
  have e := hc x xok
  rw [(mem_cell _ _ _).mp hx] at e
  rw [← l,← r]
  exact congrArg (fun v : Measure (State p) => v U) (atom_law P prob ht T e).map_eq

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.offset_law
