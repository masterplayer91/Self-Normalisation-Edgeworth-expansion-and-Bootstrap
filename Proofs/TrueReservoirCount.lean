import ReservoirCounts
import KeptRows
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical Function
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalTwoBands TrueBoundedComponent EmpiricalFrequency PolynomialBandShift
variable {I E:Type*}[Fintype I][MeasurableSpace E]
def sampleMask (S:I→Set E)(x:I→E)(i:I):Bool:=decide (x i∈S i)
theorem mark_fiber (S:I→Set E)(m:I→Bool):{x:I→E|sampleMask S x=m}=partition S m:=by
  ext x;constructor
  · intro h
    intro i _
    have b:=congrFun h i
    cases e:m i <;>simp [sampleMask,e] at b ⊢ <;>exact b
  · intro h
    funext i
    have b:=h i (Set.mem_univ i)
    cases e:m i <;>simp [sampleMask,e] at b ⊢ <;>exact b

theorem mark_probability (μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)(ms:∀i,MeasurableSet (S i))
    (g:(I→Bool)→Prop):
    (Measure.pi μ).real {x:I→E|g (sampleMask S x)} = ∑m:I→Bool,if g m then (weight μ S m).toReal else 0:=by
  let Z:=fun m:I→Bool=>if g m then partition S m else ∅
  have d:Pairwise (Disjoint on Z):=by
    intro a b neq
    change Disjoint (Z a) (Z b)
    by_cases aa:g a <;>by_cases bb:g b <;>simp [Z,aa,bb,partition_disjoint S neq]
  have mz(m):MeasurableSet (Z m):=by by_cases h:g m <;>simp [Z,h,partition_m S ms m]
  have all:{x:I→E|g (sampleMask S x)}=⋃m,Z m:=by
    ext x;simp only [Set.mem_setOf_eq,mem_iUnion]
    constructor
    · intro h;exact ⟨sampleMask S x,by simp [Z,h,←mark_fiber]⟩
    · rintro ⟨m,hm⟩;by_cases g0:g m
      · have eq:sampleMask S x=m:=by simpa [Z,g0,←mark_fiber] using hm
        rwa [eq]
      · simp [Z,g0] at hm
  rw [all,measureReal_iUnion_fintype d mz]
  apply sum_congr rfl;intro m _
  by_cases h:g m
  · simp only [Z,h,if_true,partition,weight,measureReal_def,Measure.pi_pi]
  · simp [Z,h]

theorem empirical_count_good {N l p:ℕ}[NeZero N](K:ℝ)(z:Rows N p){e:ℝ}(kept:markFrac (fun i=>flag K (z i))≤e):
    (Measure.pi (fun _:Fin l=>indexLaw N)).real {σ:Fin l→Fin N|(countM (sampleMask (fun _=>keptIndices K z) σ):ℝ)≤(1-e)*l/4}
    ≤exp (-((1-e)*l)/4):=by
  rw [mark_probability (fun _:Fin l=>indexLaw N) (fun _=>keptIndices K z) (fun _=>(Set.toFinite _).measurableSet) (fun a=>(countM a:ℝ)≤(1-e)*l/4)]
  simpa only [Fintype.card_fin] using weight_count_bad (fun _:Fin l=>indexLaw N) (fun _=>keptIndices K z)
    (fun _=>(Set.toFinite _).measurableSet) (α:=1-e) (fun _=>by rw [kept_mass];linarith)

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.empirical_count_good
