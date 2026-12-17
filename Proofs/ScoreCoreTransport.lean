import PrimitiveOrthantCores
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT
variable {p:ℕ}{Ω Θ:Type}[MeasurableSpace Ω][MeasurableSpace Θ]

theorem score_pullback (μ:Measure Ω)[IsProbabilityMeasure μ](Q:Measure Θ)[IsProbabilityMeasure Q]
    (g:Θ→Ω)(mp:MeasurePreserving g Q μ)(X:Ω→EV p)(xm:Measurable X){β B κ:ℝ}(core:ScoreCore μ X β B κ):
    ScoreCore Q (fun y=>X (g y)) β B κ:=by
  obtain ⟨S,sm,mass,c,prop⟩:=core
  have f:(Q.real (g⁻¹'S))=μ.real S:=by simpa only [←mp.map_eq,map_measureReal_apply mp.measurable sm]
  refine ⟨g⁻¹'S,mp.measurable sm,mass.trans_eq f.symm,c,?_⟩
  have m:Measurable (fun x:Ω=>X x-c):=xm.sub measurable_const
  have same: (fun x:Θ=>X (g x)-c)=(fun y=>X y-c)∘g:=rfl
  rw [same,←Measure.map_map m mp.measurable,conditional_map Q μ g mp.measurable mp.map_eq S sm]
  exact prop

theorem score_monotone [NeZero p] (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→EV p){β β' B B' κ κ':ℝ}
    (h:ScoreCore μ X β B κ)(m:β'≤β)(b:B≤B')(v:κ'≤κ):ScoreCore μ X β' B' κ':=by
  obtain ⟨S,sm,mas,c,prop⟩:=h;exact ⟨S,sm,m.trans mas,c,core_mono prop b v⟩

theorem score_translate (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→EV p)(d:EV p){β B κ:ℝ}
    (h:ScoreCore μ X β B κ):ScoreCore μ (fun z=>X z-d) β B κ:=by
  obtain ⟨S,sm,mas,c,prop⟩:=h
  refine ⟨S,sm,mas,c-d,?_⟩
  simpa only [sub_sub_sub_cancel_right] using prop

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.score_pullback
