import SequentialRowExpansion
open MeasureTheory Set Function Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]

theorem iid_integral (P:Measure E)[IsProbabilityMeasure P](f:Test E)(n:ℕ)(x:E):
    ((step P)^[n] f).value x=
      ∫ y:Fin n→E,f.value (x+∑ i,y i) ∂Measure.pi (fun _=>P):=by
  classical
  induction n generalizing x with
  | zero=> simp
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    let μ:=Measure.pi (fun _ : Fin n=>P)
    let F:= fun z:E×(Fin n→E)=>f.value (x+z.1+∑i,z.2 i)
    have meas:Measurable (fun z:E×(Fin n→E)=>x+z.1+∑ i,z.2 i):=by fun_prop
    have hi:Integrable F (P.prod μ):= f.integrable_comp _ meas
    have cut:=measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>P) 0
    have pull:=cut.integral_comp' F
    change (∫y, ((step P)^[n] f).value (x+y) ∂P)=_
    simp_rw [ih]
    change (∫y,∫z,F (y,z) ∂μ ∂P)=_
    rw [←integral_prod F hi]
    rw [←pull]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [F,MeasurableEquiv.piFinSuccAbove]
    rw [Fin.sum_univ_succ]
    simp [add_assoc,Fin.zero_succAbove];rfl

theorem iid_event (P:Measure E)[IsProbabilityMeasure P](A:Set E)(ma:MeasurableSet A)(n:ℕ)(x:E):
    ((step P)^[n] (indicatorTest A ma)).value x=
      (Measure.pi (fun _:Fin n=>P)).real {y|x+∑ i,y i∈A}:=by
  rw [iid_integral]
  let U:=(fun y:Fin n→E=>x+∑i,y i) ⁻¹' A
  have um:MeasurableSet U:=(show Measurable (fun y:Fin n→E=>x+∑i,y i) from by fun_prop) ma
  change (∫y:Fin n→E,A.indicator (fun _=>1) (x+∑i,y i) ∂Measure.pi (fun _=>P))=_
  have eq:(fun y:Fin n→E=>A.indicator (fun _=> (1:ℝ)) (x+∑i,y i))=U.indicator (fun _=>1):=by classical
                                                                                             ext y;by_cases hy:x+∑i,y i∈A <;>simp [U,Set.indicator,Set.mem_preimage,hy]
  rw [eq,integral_indicator um]
  simp [U,Measure.real,smul_eq_mul]
  rfl

theorem iid_event_expansion (P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (A:Set E)(ma:MeasurableSet A)(n k:ℕ)(kn:k≤n)(x:E){ε:ℝ}(ep:0≤ε)
    (remainder:∀m,m+k≤n → |(mixed P G (n-k) m ((defect P G)^[k] (indicatorTest A ma))).value x|≤ε):
    |(Measure.pi (fun _:Fin n=>P)).real {y|x+∑ i,y i∈A}-
      ∑j ∈ range k,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ma))).value x|
    ≤(n.choose k:ℝ)*ε :=by
  rw [←iid_event P A ma]
  exact row_replacement_bound P G n k kn _ x ep remainder

end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.iid_event_expansion
