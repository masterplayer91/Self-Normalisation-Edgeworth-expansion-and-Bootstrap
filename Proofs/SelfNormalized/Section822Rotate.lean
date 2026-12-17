import SelfNormalized.Section822Draw
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H T:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}

def reflected (o:Orient p) (h:Vec p→ℝ) := h ∘ reflect o
theorem reflect_back (o:Orient p) (x:Vec p) : reflect o (reflect o x)=x := by
  funext j
  simp only [reflect,←mul_assoc,←sq,pm_sq,one_mul]

theorem score_rotated (o:Orient p) (sc:Score P h L) :
    Score (law o P) (reflected o h) L := by
  have hm:Measurable (reflected o h):=sc.meas.comp (reflect_meas _)
  have q: (reflected o h) ∘ reflect o=h:=by
    funext x;simp [reflected,reflect_back]
  have et(f:Vec p→ℝ)(fm:Measurable f) :
      (∫x,f x ∂(law o P:Measure (Vec p)))=∫x,f (reflect o x) ∂(P:Measure (Vec p)) :=
    integral_map (reflect_meas _).aemeasurable fm.aestronglyMeasurable
  have it(f:Vec p→ℝ)(fm:Measurable f) :
      Integrable f (law o P:Measure (Vec p)) ↔ Integrable (f ∘ reflect o) (P:Measure (Vec p)) :=
    integrable_map_measure fm.aestronglyMeasurable (reflect_meas _).aemeasurable
  refine ⟨hm,(it _ hm).mpr (by rw [q];exact sc.int),?_,
    ⟨hm.pow_const 2,fun _=>sq_nonneg _,(it _ (hm.pow_const 2)).mpr ?_,?_⟩⟩
  · rw [et _ hm]
    simpa only [reflected,Function.comp_apply,reflect_back] using sc.zero
  · simpa only [reflected,Function.comp_def,reflect_back] using sc.second.int
  · rw [et _ (hm.pow_const 2)]
    simpa only [reflected,Function.comp_apply,reflect_back] using sc.second.est

def idx (J:Finset (Fin p)):Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding

theorem forall_idx (J:Finset (Fin p)) (g:Fin p→Prop) :
    (∀j,g (idx J j)) ↔ ∀j∈J,g j := by
  constructor
  · intro h j hj
    have mj:j∈Set.range (J.orderEmbOfFin rfl):=by rwa [J.range_orderEmbOfFin rfl]
    obtain ⟨l,rfl⟩:=mj
    exact h l
  · exact fun h l=>h _ (J.orderEmbOfFin_mem rfl l)

def opposite (o:Orient p):Orient p:=fun i=> !(o i)
theorem back (o:Orient p):opposite (opposite o)=o:=by funext j;simp [opposite]
theorem pm_opp (o:Orient p) (j:Fin p):pm (opposite o j) = -pm (o j):=by
  unfold opposite
  cases o j <;>simp [pm]

theorem avg_pair (f:Orient p→ℝ) :
    avg (fun o=>(f o+f (opposite o))/2)=avg f := by
  let e:Orient p≃Orient p:=⟨opposite,opposite,back,back⟩
  have g:(∑o,f (opposite o))=∑o,f o:=Equiv.sum_comp e f
  unfold avg
  rw [←sum_div,sum_add_distrib,g];ring

end OrdinaryWildThreeHalves.EvenFit.Signed
