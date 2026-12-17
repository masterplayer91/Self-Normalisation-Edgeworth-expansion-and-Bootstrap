import CenteredLiftReservoir
import ReservoirCounts
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace SelfNormalized.EmpiricalReservoir
open Experiments PolynomialBandShift EmpiricalTwoBands
variable {p k d N m:ℕ}[NeZero N]
abbrev active {I:Type*}(a:I→Bool):= {i:I // a i=true}
abbrev inactive {I:Type*}(a:I→Bool):= {i:I // ¬a i=true}
def coreLaw (K:ℝ)(z:Rows N p):Measure (Fin N):=conditional (indexLaw N) (keptIndices K z)
def restLaw (K:ℝ)(z:Rows N p):Measure (Fin N):=conditional (indexLaw N) (keptIndices K z)ᶜ
instance (K:ℝ)(z:Rows N p):IsProbabilityMeasure (coreLaw K z):=conditional_prob ..
instance (K:ℝ)(z:Rows N p):IsProbabilityMeasure (restLaw K z):=conditional_prob ..

/-- Given the actual binary mask of the common empirical row index, all
marked labels may be integrated as iid uniform draws on the retained subset,
independently of the other labels. The background can then be held fixed. -/
theorem left_right (K:ℝ)(z:Rows N p)(a:Fin m→Bool):
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _:Fin m=>Fin N) (fun i=>a i=true))
      (conditioned (fun _:Fin m=>indexLaw N) (fun _=>keptIndices K z) a)
      ((Measure.pi (fun _:active a=>coreLaw K z)).prod (Measure.pi (fun _:inactive a=>restLaw K z))):=by
  let Q:=fun i:Fin m=>conditional (indexLaw N) (if a i then keptIndices K z else (keptIndices K z)ᶜ)
  have raw:=measurePreserving_piEquivPiSubtypeProd (α:=fun _:Fin m=>Fin N) Q (fun i=>a i=true)
  have yes:(fun i:active a=>Q i)=fun _:active a=>coreLaw K z:=by funext i;simp [Q,i.2,coreLaw]
  have no:(fun i:inactive a=>Q i)=fun _:inactive a=>restLaw K z:=by funext i;simp [Q,i.2,restLaw]
  rw [yes,no] at raw;exact raw

/-- Under that same full mask, the normalized, centered lift of the retained
rows has the product law used by the positive-count smoothing theorem. The
complementary labels are untouched and independent of that entire lift. -/
theorem split_lift (F:Frame p k d)(K:ℝ)(z:Rows N p)(m₀:V p)(a:Fin m→Bool):
    let μ:=keptRows K z m₀
    let Y:=fun b:Fin N=>centeredLift F μ (z b+m₀)
    MeasurePreserving (fun b:Fin m→Fin N=>((fun i:active a=>Y (b i)),fun i:inactive a=>b i))
      (conditioned (fun _:Fin m=>indexLaw N) (fun _=>keptIndices K z) a)
      ((Measure.pi (fun _:active a=>centeredLiftLaw F μ)).prod (Measure.pi (fun _:inactive a=>restLaw K z))):=by
  intro μ Y
  have one:MeasurePreserving Y (coreLaw K z) (centeredLiftLaw F μ):=
    (show MeasurePreserving (centeredLift F μ) μ (centeredLiftLaw F μ) from ⟨meas_centerLift _ _,rfl⟩).comp
      (show MeasurePreserving (fun b=>z b+m₀) (coreLaw K z) μ from ⟨measurable_of_finite _,rfl⟩)
  let P:=Measure.pi (fun _:active a=>coreLaw K z)
  let Q:=Measure.pi (fun _:active a=>centeredLiftLaw F μ)
  let H:=Measure.pi (fun _:inactive a=>restLaw K z)
  let split:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:Fin m=>Fin N) (fun i=>a i=true)
  let G:=fun g:active a→Fin N=>fun i=>Y (g i)
  have many:MeasurePreserving G P Q:=measurePreserving_pi (fun _:active a=>coreLaw K z) (fun _:active a=>centeredLiftLaw F μ) (f:=fun _:active a=>Y) (fun _=>one)
  have pair:MeasurePreserving (Prod.map G id) (P.prod H) (Q.prod H):=many.prod (MeasurePreserving.id H)
  have lr:MeasurePreserving split (conditioned (fun _:Fin m=>indexLaw N) (fun _=>keptIndices K z) a) (P.prod H):=left_right K z a
  have comp:=pair.comp lr
  have eq:(Prod.map G id ∘ split)=(fun b:Fin m→Fin N=>((fun i:active a=>Y (b i)),fun i:inactive a=>b i)):=rfl
  rw [eq] at comp
  exact comp

/-- In the split law, any measurable test of the retained lifts and arbitrary
discarded-row labels is integrated exactly by conditioning on the latter. -/
theorem freeze_integral (F:Frame p k d)(K:ℝ)(z:Rows N p)(m₀:V p)(a:Fin m→Bool):
    let μ:=keptRows K z m₀
    let L:=Measure.pi fun _:active a=>centeredLiftLaw F μ
    let H:=Measure.pi fun _:inactive a=>restLaw K z
    ∀f:(active a→EmpiricalOrdinary.EV k)×(inactive a→Fin N)→ℝ,Measurable f→Integrable f (L.prod H)→
      (∫b:Fin m→Fin N,f ((fun i:active a=>centeredLift F μ (z (b i)+m₀)),fun i:inactive a=>b i)
        ∂conditioned (fun _:Fin m=>indexLaw N) (fun _=>keptIndices K z) a)
      =∫w,∫v,f (v,w) ∂L ∂H:=by
  intro μ L H f fm int
  have mp:=split_lift F K z m₀ a
  have im:=integral_map (μ:=conditioned (fun _:Fin m=>indexLaw N) (fun _=>keptIndices K z) a) mp.measurable.aemeasurable fm.aestronglyMeasurable
  rw [mp.map_eq] at im
  exact im.symm.trans (integral_prod_symm f int)

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.freeze_integral
