import PopulationAssembly
import CommonSigned

noncomputable section
namespace SelfNormalized.ExitSectors
open Finset MeasureTheory ProbabilityTheory Real Specification Experiments PopulationAssembly RowCoefficient
open scoped BigOperators Function

/-- Endpoint representation. The lower exit is an upper face for -x, the upper exit for x. -/
structure Ends (I : Set ℝ) where
  lo : ℝ
  hi : ℝ
  loStrict : Bool
  hiStrict : Bool
  outside : ∀x, x∉I ↔ WildFourier.face loStrict (-lo) (-x) ∨ WildFourier.face hiStrict hi x
  separate : ∀x, ¬(WildFourier.face loStrict (-lo) (-x) ∧ WildFourier.face hiStrict hi x)

/-- Exact at atoms, including singleton or empty intervals. -/
theorem exists_canonical_ends {I : Set ℝ} (hI : I.OrdConnected) (lb : BddBelow I) (ub : BddAbove I) :
    ∃ e : Ends I, (I.Nonempty → e.lo=sInf I ∧ e.hi=sSup I) ∧ (I=∅ → e.lo=0 ∧ e.hi=0) := by
  classical
  by_cases e : I.Nonempty
  · let a:=sInf I
    let b:=sSup I
    have ab : a≤b := csInf_le_csSup lb ub e
    have inner (x : ℝ) (ax:a<x) (xb:x<b) : x∈I := by
      obtain ⟨y,hy,hyx⟩:=exists_lt_of_csInf_lt e ax
      obtain ⟨z,hz,hxz⟩:=exists_lt_of_lt_csSup e xb
      exact hI.out hy hz ⟨hyx.le,hxz.le⟩
    let lo := decide (a∈I)
    let hi := decide (b∈I)
    have low (x : ℝ) : WildFourier.face lo (-a) (-x) ↔ x<a ∨ (x=a ∧ a∉I) := by
      by_cases h : a∈I <;> simp [WildFourier.face,lo,h] <;> exact le_iff_lt_or_eq
    have high (x : ℝ) : WildFourier.face hi b x ↔ b<x ∨ (x=b ∧ b∉I) := by
      by_cases h : b∈I <;> simp [WildFourier.face,hi,h] <;> exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    refine ⟨⟨a,b,lo,hi,?_,?_⟩,fun _=>⟨rfl,rfl⟩,fun empty=>(Set.not_nonempty_empty (empty ▸ e)).elim⟩
    · intro x;rw [low,high]
      constructor
      · intro hx
        rcases lt_trichotomy x a with xl|xa|ax
        · exact Or.inl (Or.inl xl)
        · exact Or.inl (Or.inr ⟨xa,xa ▸ hx⟩)
        rcases lt_trichotomy x b with xb|eq|bx
        · exact (hx (inner x ax xb)).elim
        · exact Or.inr (Or.inr ⟨eq,eq ▸ hx⟩)
        · exact Or.inr (Or.inl bx)
      · rintro ((h|⟨rfl,h⟩)|(h|⟨rfl,h⟩)) mem
        · exact (not_lt_of_ge (csInf_le lb mem)) h
        · exact h mem
        · exact (not_lt_of_ge (le_csSup ub mem)) h
        · exact h mem
    · intro x;rw [low,high]
      rintro ⟨(ax|⟨xa,ha⟩), (bx|⟨xb,hb⟩)⟩
      · linarith
      · linarith
      · linarith
      · obtain ⟨y,hy⟩:=e
        have ay : a≤y:=csInf_le lb hy
        have yb : y≤b:=le_csSup ub hy
        have ya : y=a:=by linarith
        exact ha (ya ▸ hy)
  · have h : I=∅:=Set.not_nonempty_iff_eq_empty.mp e
    refine ⟨⟨0,0,false,true,?_,?_⟩,fun ne=>(e ne).elim,fun _=>⟨rfl,rfl⟩⟩
    · intro x;simp [h,WildFourier.face];exact le_or_gt x 0
    · intro x;simp [WildFourier.face]

theorem exists_ends {I : Set ℝ} (hI : I.OrdConnected) (lb : BddBelow I) (ub : BddAbove I) :
    Nonempty (Ends I) := by
  obtain ⟨e,_⟩:=exists_canonical_ends hI lb ub;exact ⟨e⟩

theorem bounded_ends {I : Set ℝ} (hI : I.OrdConnected) {H : ℝ} (hn:0≤H) (sub:I⊆Set.Icc (-H) H) :
    ∃e:Ends I, |e.lo|≤H ∧ |e.hi|≤H := by
  have low : -H∈lowerBounds I:=fun i hi=>(sub hi).1
  have hi : H∈upperBounds I:=fun i hi=>(sub hi).2
  obtain ⟨e,when,empty⟩:=exists_canonical_ends hI ⟨_,low⟩ ⟨_,hi⟩
  refine ⟨e,?_⟩
  by_cases ne : I.Nonempty
  · obtain ⟨lo,up⟩:=when ne;rw [lo,up]
    have a:=le_csInf ne low
    have b:=csSup_le ne hi
    have c:=csInf_le_csSup ⟨_,low⟩ ⟨_,hi⟩ ne
    exact ⟨abs_le.mpr ⟨a,c.trans b⟩,abs_le.mpr ⟨a.trans c,b⟩⟩
  · obtain ⟨lo,up⟩:=empty (Set.not_nonempty_iff_eq_empty.mp ne)
    simp [lo,up,hn]

def choices {p k} {I : Fin p→Set ℝ} (e : ∀j,Ends (I j)) (sel : Fin k→Fin p) (mask : Fin k→Bool) :
    Set (Vec p) :=
  {x | ∀i, if mask i then WildFourier.face (e (sel i)).hiStrict (e (sel i)).hi (x (sel i))
     else WildFourier.face (e (sel i)).loStrict (-(e (sel i)).lo) (-x (sel i))}

/-- All phase-space inputs (sample, signed proxy, and Gaussian) use the same oriented projection. -/
theorem choices_oriented {p k} {I : Fin p→Set ℝ} (e : ∀j,Ends (I j)) (sel : Fin k→Fin p) (mask : Fin k→Bool) :
    choices e sel mask = (selectOriented sel (fun i=>if mask i then 1 else -1)) ⁻¹'
    ProjectedSandwich.event (fun i=>if mask i then (e (sel i)).hiStrict else (e (sel i)).loStrict)
       (fun i=>if mask i then (e (sel i)).hi else -(e (sel i)).lo) := by
  ext x
  change (∀i,_) ↔ ∀i,_
  apply forall_congr';intro i;cases h:mask i <;> simp [h,selectOriented]

theorem choices_measurable {p k} {I : Fin p→Set ℝ} (e : ∀j,Ends (I j)) (sel : Fin k→Fin p) (mask : Fin k→Bool) :
    MeasurableSet (choices e sel mask) := by
  unfold choices
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  cases h:mask i <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · unfold WildFourier.face; split
    · exact measurableSet_lt measurable_const (measurable_pi_apply _).neg
    · exact measurableSet_le measurable_const (measurable_pi_apply _).neg
  · unfold WildFourier.face; split
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · exact measurableSet_le measurable_const (measurable_pi_apply _)

theorem disjoint_choices {p k} {I : Fin p→Set ℝ} (e : ∀j,Ends (I j)) (sel : Fin k→Fin p) :
    Pairwise (Disjoint on choices e sel) := by
  intro a b ne;apply Set.disjoint_left.mpr;intro x ha hb
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ne
  specialize ha i;specialize hb i
  cases da:a i <;> cases db:b i <;> simp_all
  · exact (e (sel i)).separate _ ⟨ha,hb⟩
  · exact (e (sel i)).separate _ ⟨hb,ha⟩

theorem union_choices {p k} {I : Fin p→Set ℝ} (e : ∀j,Ends (I j)) (sel : Fin k→Fin p)
    (J : Finset (Fin p)) (range : Set.range sel = ↑J) :
    {x | J ⊆ violations I x} = ⋃ m,choices e sel m := by
  classical
  ext x;rw [Set.mem_iUnion]
  change (J⊆violations I x) ↔ ∃mask:Fin k→Bool, ∀i, _
  have vm (j): j∈violations I x ↔ x j∉I j := by simp [violations,ProjectionSummation.exitPattern]
  constructor
  · intro h;refine ⟨fun i=>decide (WildFourier.face (e (sel i)).hiStrict (e (sel i)).hi (x (sel i))),?_⟩
    intro i
    have mem : sel i ∈J := by change sel i∈(↑J:Set _);rw [←range];exact Set.mem_range_self _
    rcases ((e (sel i)).outside _).mp ((vm _).mp (h mem)) with lo|hi
    · by_cases hi:WildFourier.face (e (sel i)).hiStrict (e (sel i)).hi (x (sel i)) <;> simp [hi,lo]
    · simp [hi]
  · rintro ⟨mask,hm⟩ j hj
    have jr : j∈Set.range sel := by rw [range];exact hj
    obtain ⟨i,rfl⟩:=jr
    apply (vm _).mpr;apply ((e _).outside _).mpr
    specialize hm i;cases h:mask i <;> simp_all

/-- No factor 2^k occurs: the sectors, including all boundary atoms, are disjoint. -/
theorem measure_splits {p k Ω} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω→Vec p) (hX : Measurable X) {I : Fin p→Set ℝ} (e : ∀j,Ends (I j)) (sel : Fin k→Fin p)
    (J : Finset (Fin p)) (range : Set.range sel = ↑J) :
    μ.real {x | J⊆violations I (X x)} = ∑mask, μ.real (X ⁻¹' choices e sel mask) := by
  change μ.real (X ⁻¹' {x | J⊆violations I x})=_
  rw [union_choices e sel J range,Set.preimage_iUnion]
  exact measureReal_iUnion_fintype (fun i j h=>Disjoint.preimage _ (disjoint_choices e sel h))
    (fun i=>(choices_measurable e sel i).preimage hX)

/-- Transfer arbitrary per-sector estimates with a common constant to the entire joint exit. -/
theorem transfer {α : Type*} [Fintype α] (L G : α→ℝ) {C : ℝ} (h : ∀i,|L i|≤C*G i) :
    |∑i,L i|≤C*∑i,G i := by
  calc
    _ ≤ ∑i,|L i|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i,C*G i:=Finset.sum_le_sum fun i _=>h i
    _ = _ := (Finset.mul_sum ..).symm

end SelfNormalized.ExitSectors
