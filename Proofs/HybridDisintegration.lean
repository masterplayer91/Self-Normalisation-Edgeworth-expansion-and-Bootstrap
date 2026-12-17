import HybridCounts
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
variable {I Ω E:Type*}[Fintype I][MeasurableSpace Ω][NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

theorem marked_measure (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](S:I→Set Ω)(ms:∀i,MeasurableSet (S i)):
    Measure.pi μ=∑t:I→Bool,weight μ S t • conditioned μ S t:=by
  ext s hs
  rw [Measure.finset_sum_apply]
  simpa only [Measure.smul_apply,smul_eq_mul] using marked_probability μ S ms s hs

theorem mark_integral (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](S:I→Set Ω)(ms:∀i,MeasurableSet (S i))
    (f:(I→Ω)→ℝ)(mf:Measurable f){C:ℝ}(b:∀x,‖f x‖≤C):
    (∫x,f x ∂Measure.pi μ)=∑t:I→Bool,(weight μ S t).toReal*(∫x,f x ∂conditioned μ S t):=by
  have fin(t:I→Bool):weight μ S t≠⊤:=ENNReal.prod_ne_top (fun i _=>measure_ne_top _ _)
  have int(t:I→Bool):Integrable f (conditioned μ S t):=by
    haveI:IsProbabilityMeasure (conditioned μ S t):=by unfold conditioned;infer_instance
    exact (integrable_const (μ:=conditioned μ S t) C).mono' mf.aestronglyMeasurable (ae_of_all _ b)
  rw [marked_measure μ S ms,integral_finset_sum_measure (fun t _=>(int t).smul_measure (fin t))]
  simp only [integral_smul_measure,smul_eq_mul]

def background (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](a t:I→Bool)(S:Set Ω):Measure (inactive t→Ω):=
  Measure.pi (fun i:inactive t=>conditional (μ i) (majorSet a S i)ᶜ)
instance background_prob (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](a t:I→Bool)(S:Set Ω):
    IsProbabilityMeasure (background μ a t S):=by unfold background;infer_instance

/-- The selected rows share exactly one conditional law and are independent
of every unselected original/reference row, without changing the experiment. -/
theorem split_hybrid (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](P:Measure Ω)[IsProbabilityMeasure P]
    (a t:I→Bool)(S:Set Ω)(onA:∀i,a i=true→μ i=P)(nz:weight μ (majorSet a S) t≠0)
    (Z:Ω→E)(zm:Measurable Z):
    MeasurePreserving (fun x:I→Ω=>((fun i:active t=>Z (x i)),fun i:inactive t=>x i))
      (conditioned μ (majorSet a S) t)
      ((Measure.pi (fun _:active t=>(conditional P S).map Z)).prod (background μ a t S)):=by
  let Q:=fun i:I=>conditional (μ i) (if t i then majorSet a S i else (majorSet a S i)ᶜ)
  let e:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:I=>Ω) (fun i=>t i=true)
  have lr:=measurePreserving_piEquivPiSubtypeProd (α:=fun _:I=>Ω) Q (fun i=>t i=true)
  have yes:(fun i:active t=>Q i)=fun _:active t=>conditional P S:=by
    funext i
    have am:=masked_only_major μ a t S nz i.2
    simp [Q,i.2,majorSet,am,onA _ am]
  have no:(fun i:inactive t=>Q i)=fun i:inactive t=>conditional (μ i) (majorSet a S i)ᶜ:=by funext i;simp [Q,i.2]
  rw [yes,no] at lr
  haveI:IsProbabilityMeasure ((conditional P S).map Z):=isProbabilityMeasure_map zm.aemeasurable
  have m:=measurePreserving_pi (fun _:active t=>conditional P S) (fun _:active t=>(conditional P S).map Z)
    (f:=fun _:active t=>Z) (fun _=>show MeasurePreserving Z (conditional P S) ((conditional P S).map Z) from ⟨zm,rfl⟩)
  exact (m.prod (MeasurePreserving.id (background μ a t S))).comp lr

/-- The actual masked leave-one-out sum, including an arbitrary common
translation and a fitted centering shift c of every retained row. Inactive
labels stay frozen in the outer integral. -/
theorem hybrid_frozen_sum (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](P:Measure Ω)[IsProbabilityMeasure P]
    (a t:I→Bool)(S:Set Ω)(onA:∀i,a i=true→μ i=P)(nz:weight μ (majorSet a S) t≠0)
    (Y:I→Ω→E)(ym:∀i,Measurable (Y i))(Z:Ω→E)(zm:Measurable Z)(c:E)
    (same:∀i,a i=true→∀v,Y i v=Z v+c)(f:E→ℝ)(fm:Measurable f){C:ℝ}(bd:∀z,‖f z‖≤C)(y:E):
    (∫x:I→Ω,f (y+∑i,Y i (x i)) ∂conditioned μ (majorSet a S) t)=
      ∫w,∫v,f (y+(∑i:active t,v i)+(Fintype.card (active t)) • c+∑i:inactive t,Y i (w i))
        ∂Measure.pi (fun _:active t=>(conditional P S).map Z) ∂background μ a t S:=by
  let L:=Measure.pi (fun _:active t=>(conditional P S).map Z)
  let H:=background μ a t S
  let F:=fun u:(active t→E)×(inactive t→Ω)=>f (y+(∑i:active t,u.1 i)+(Fintype.card (active t)) • c+∑i:inactive t,Y i (u.2 i))
  have im:Measurable F:=by dsimp only [F]; apply fm.comp;fun_prop
  haveI:IsProbabilityMeasure ((conditional P S).map Z):=isProbabilityMeasure_map zm.aemeasurable
  have int:Integrable F (L.prod H):=(integrable_const (μ:=L.prod H) C).mono' im.aestronglyMeasurable (ae_of_all _ (fun _=>bd _))
  have mp:=split_hybrid μ P a t S onA nz Z zm
  have eq:=integral_map (μ:=conditioned μ (majorSet a S) t) mp.measurable.aemeasurable im.aestronglyMeasurable
  rw [mp.map_eq] at eq
  rw [←integral_prod_symm F int,eq]
  apply integral_congr_ae;filter_upwards with x
  apply congrArg f
  rw [←Fintype.sum_subtype_add_sum_subtype (fun i=>t i=true) (fun i=>Y i (x i))]
  have ac:(∑i:active t,Y i (x i))=∑i:active t,(Z (x i)+c):=by
    apply sum_congr rfl;intro i _;exact same _ (masked_only_major μ a t S nz i.2) _
  rw [ac,sum_add_distrib,sum_const,card_univ];abel

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.hybrid_frozen_sum
#print axioms SelfNormalized.EmpiricalReservoir.mark_integral
