import SelfNormalized.Section829BoxMode
import SelfNormalized.Section829Box
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

set_option maxHeartbeats 200000
theorem shifted_freq_cont (a:NumSpace p):Continuous (fun z:NumSpace p=>rectFourier z a):=by
  by_cases pos:∀i,0≤a i
  · have eq: (fun z:NumSpace p=>rectFourier z a)=
        (fun z:NumSpace p=>∏i,segmentProfile (z i) (a i)):=
      funext fun z=>moving_integral_factor z a pos
    rw [eq]
    refine continuous_finset_prod (f:=fun i (z:NumSpace p)=>segmentProfile (z i) (a i)) Finset.univ ?_
    intro i _
    have f:Continuous (fun z:NumSpace p=>z i):=continuous_apply i
    have g:Continuous (fun _:NumSpace p=>a i):=continuous_const
    have hg:=segmentProfile_continuous.comp (f.prodMk g)
    change Continuous (fun z:NumSpace p=>segmentProfile (z i) (a i)) at hg
    exact hg
  have empty:Icc (-a) a=∅:=by
    apply Set.eq_empty_of_forall_not_mem
    intro x hx
    apply pos
    intro i
    have r:(-a i)≤a i:=(hx.1 i).trans (hx.2 i)
    linarith only [r]
  have eq (z:NumSpace p):rectFourier z a=0:=by
    rw [rectFourier,empty,setIntegral_empty]
  simp_rw [eq]
  exact continuous_const

end SelfNormalized.TwoRunBounds.Pop
end
