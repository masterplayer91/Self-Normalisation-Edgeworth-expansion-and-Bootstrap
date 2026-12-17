import ReservoirSplit
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical Function
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open EmpiricalOrdinary
variable {I E:Type*}[Fintype I][MeasurableSpace E]

def blocks (I:Type*)[Fintype I](G:ℕ):((Fin G × Fin (Fintype.card I/G)) ⊕ Fin (Fintype.card I%G)) ≃ I :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];exact Nat.div_add_mod _ _)

def flatten (a b:ℕ) (E:Type*)[MeasurableSpace E]:(Fin a→Fin b→E) ≃ᵐ (Fin a×Fin b→E):=
  {toFun:=fun x v=>x v.1 v.2,invFun:=fun x i j=>x (i,j),left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
   measurable_toFun:=by change Measurable (fun x:Fin a→Fin b→E=>fun v:Fin a×Fin b=>x v.1 v.2);fun_prop,measurable_invFun:=by change Measurable (fun x:Fin a×Fin b→E=>fun i j=>x (i,j));fun_prop}

theorem ungroup (a b:ℕ)(μ:Measure E)[IsProbabilityMeasure μ]:
    MeasurePreserving (flatten a b E) (Measure.pi fun _:Fin a=>Measure.pi fun _:Fin b=>μ)
      (Measure.pi fun _:Fin a×Fin b=>μ):=by
  refine ⟨(flatten ..).measurable,(Measure.pi_eq (fun S hS=>?_)).symm⟩
  rw [Measure.map_apply (flatten ..).measurable (MeasurableSet.univ_pi hS)]
  have pre:(flatten a b E)⁻¹'(Set.univ.pi S)=Set.univ.pi (fun i:Fin a=>Set.univ.pi (fun j:Fin b=>S (i,j))):=by
    ext x;simp only [Set.mem_preimage,Set.mem_univ_pi,flatten,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
    exact ⟨fun h i j=>h (i,j),fun h q=>h q.1 q.2⟩
  rw [pre,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

/-- Group the retained rows into equally-sized independent rectangular blocks
plus fewer than G leftover rows, all under their actual product measure. -/
theorem regroup (μ:Measure E)[IsProbabilityMeasure μ](G:ℕ):
    let M:=Fintype.card I
    let e:=blocks I G
    MeasurePreserving
      (fun x:I→E=>((fun (i:Fin G)(j:Fin (M/G))=>x (e (.inl (i,j)))),fun r:Fin (M%G)=>x (e (.inr r))))
      (Measure.pi fun _:I=>μ)
      ((Measure.pi (fun _:Fin G=>Measure.pi (fun _:Fin (M/G)=>μ))).prod (Measure.pi (fun _:Fin (M%G)=>μ))):=by
  intro M e
  let IQ:=(Fin G×Fin (M/G))⊕Fin (M%G)
  let flat:=flatten G (M/G) E
  let permutation:=MeasurableEquiv.piCongrLeft (fun _:I=>E) e
  let split:=MeasurableEquiv.sumPiEquivProdPi (fun _:IQ=>E)
  have first:=MeasurePreserving.symm permutation (measurePreserving_piCongrLeft (fun _:I=>μ) e)
  have second:=measurePreserving_sumPiEquivProdPi (fun _:IQ=>μ)
  let L:=Measure.pi fun _:Fin (M%G)=>μ
  have third:MeasurePreserving (Prod.map flat.symm id)
        ((Measure.pi (fun _:Fin G×Fin (M/G)=>μ)).prod L)
        ((Measure.pi (fun _:Fin G=>Measure.pi (fun _:Fin (M/G)=>μ))).prod L):=
    (MeasurePreserving.symm flat (ungroup G (M/G) μ)).prod (MeasurePreserving.id L)
  exact third.comp (second.comp first)

theorem sum_regroup {A:Type*}[AddCommMonoid A](x:I→A)(G:ℕ):
    let e:=blocks I G
    (∑i,x i)=(∑i:Fin G,∑j:Fin (Fintype.card I/G),x (e (.inl (i,j))))+∑r:Fin (Fintype.card I%G),x (e (.inr r)):=by
  intro e
  rw [←e.sum_comp x,Fintype.sum_sum_type,Fintype.sum_prod_type]

/-- Cardinality paid by a surviving block. Thus each group has a fixed
linear fraction of n, uniformly over the realized good masks. -/
theorem block_fraction (G n M:ℕ)(gp:0<G){α:ℝ}(ap:0<α)(nlo:8*(G:ℝ)≤α*n)(many:α*n/4≤(M:ℝ)):
    α/(8*G)*(n:ℝ)≤(M/G:ℕ):=by
  have eq:((G:ℝ)*(M/G:ℕ)+(M%G:ℕ))=(M:ℝ):=by exact_mod_cast Nat.div_add_mod M G
  have rem:(M%G:ℕ)<(G:ℝ):=by exact_mod_cast Nat.mod_lt M gp
  have gPos:0<(G:ℝ):=by exact_mod_cast gp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [eq,nlo,many,rem]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.regroup
#print axioms SelfNormalized.EmpiricalReservoir.block_fraction
