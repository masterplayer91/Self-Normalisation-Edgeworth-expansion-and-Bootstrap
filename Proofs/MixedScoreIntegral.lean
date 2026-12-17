import TrueHybridContinuation
open MeasureTheory Finset Function
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open BootstrapInterpolation
variable {E Ω:Type}[MeasurableSpace Ω][NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

def tagged {I J X:Type}(u v:X):I ⊕ J→X:=Sum.elim (fun _=>u) (fun _=>v)
instance {I J Ω:Type}[MeasurableSpace Ω](P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q](i:I ⊕ J):
    IsProbabilityMeasure (tagged P Q i):=by cases i <;>first|exact inferInstanceAs (IsProbabilityMeasure P)|exact inferInstanceAs (IsProbabilityMeasure Q)

theorem mixed_score_integral (P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (X Z:Ω→E)(mx:Measurable X)(mz:Measurable Z)(f:Test E)(m j:ℕ)(x:E):
    let D:=P.map X
    let G:=Q.map Z
    letI:IsProbabilityMeasure D:=isProbabilityMeasure_map mx.aemeasurable
    letI:IsProbabilityMeasure G:=isProbabilityMeasure_map mz.aemeasurable
    (mixed D G m j f).value x=
      ∫v:(Fin j ⊕ Fin (m-j))→Ω,f.value (x+∑i,(tagged X Z i) (v i)) ∂Measure.pi (tagged P Q):=by
  intro D G
  letI:IsProbabilityMeasure D:=isProbabilityMeasure_map mx.aemeasurable
  letI:IsProbabilityMeasure G:=isProbabilityMeasure_map mz.aemeasurable
  let L:=Measure.pi (fun _:Fin j=>D)
  let R:=Measure.pi (fun _:Fin (m-j)=>G)
  let H:=fun w:(Fin j→E)×(Fin (m-j)→E)=>f.value (x+∑i,w.1 i+∑i,w.2 i)
  have me:Measurable (fun w:(Fin j→E)×(Fin (m-j)→E)=>x+∑i,w.1 i+∑i,w.2 i):=by fun_prop
  have ih:Integrable H (L.prod R):=f.integrable_comp _ me
  have mh:Measurable H:=f.meas.comp me
  have left:=measurePreserving_pi (fun _:Fin j=>P) (fun _:Fin j=>D) (f:=fun _=>X) (fun _=>show MeasurePreserving X P D from ⟨mx,rfl⟩)
  have right:=measurePreserving_pi (fun _:Fin (m-j)=>Q) (fun _:Fin (m-j)=>G) (f:=fun _=>Z) (fun _=>show MeasurePreserving Z Q G from ⟨mz,rfl⟩)
  have rows:=measurePreserving_sumPiEquivProdPi (ι:=Fin j) (ι':=Fin (m-j)) (tagged P Q)
  have exchange:=(left.prod right).comp rows
  have pull:=integral_map (μ:=Measure.pi (tagged (I:=Fin j) (J:=Fin (m-j)) P Q)) exchange.measurable.aemeasurable mh.aestronglyMeasurable
  rw [exchange.map_eq] at pull
  unfold mixed;rw [iid_integral];simp_rw [iid_integral]
  change (∫v,∫w,H (v,w) ∂R ∂L)=_
  rw [←integral_prod H ih,pull]
  apply integral_congr_ae;filter_upwards with v
  dsimp [H,MeasurableEquiv.sumPiEquivProdPi,tagged];rw [Fintype.sum_sum_type];simp [add_assoc]
end SelfNormalized.OrdinaryCLT
