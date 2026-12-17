import CompactPhysicalFit
import UniformShape
open Real Set Function
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open ShapeInverse
variable {E Θ:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][ProperSpace E]
  [NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]

/-- The inverse only moves the random coordinates. Extra compact parameters
(time, fitted level) participate in the uniform bound but add no coordinates
to the Fourier experiment. -/
theorem uniform_parameter_inverse {r:ℕ}(rp:1≤r)(g:E×Θ→E)(sm:ContDiff ℝ r g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(small:δ*((L:ℝ)+M)≤1/2):
    ∃K:Θ→ℝ→E→E, (∀s h,ContDiff ℝ r (K s h)) ∧
    (∀s h,|h|≤δ→∀y,K s h y=g (y+h • K s h y,s)) ∧
    (∀s h,|h|≤δ→∀y,K s h (y-h • g (y,s))=g (y,s)) ∧
    ∀j≤r,∃C:ℝ,∀s h x,‖iteratedFDeriv ℝ j (K s h) x‖≤C:=by
  let F:=fun z:E×Θ=>(g z,(0:Θ))
  have fm:ContDiff ℝ r F:=sm.prodMk contDiff_const
  have fl:LipschitzWith L F:=lip.prodMk (LipschitzWith.const 0) |>.weaken (by simp)
  have fb(z):‖F z‖≤M:=by simp [F,Prod.norm_def,bound,le_max_iff,M0]
  have fc(z)(a:R<‖z‖):F z=0:=by simp [F,cut _ a]
  obtain ⟨W,wc,fixw,revw,jets⟩:=uniform_implicit rp F fm L fl M R δ M0 dp fb fc small
  let K:=fun (s:Θ)(h:ℝ)(x:E)=>(W h (x,s)).1
  have kc(s h):ContDiff ℝ r (K s h):=contDiff_fst.comp ((wc h).comp (contDiff_id.prodMk contDiff_const))
  refine ⟨K,kc,?_,?_,?_⟩
  · intro s h hp y
    have zero:(W h (y,s)).2=0:=congrArg Prod.snd (fixw h hp (y,s))
    have e:=(congrArg Prod.fst (fixw h hp (y,s)));dsimp [F] at e
    have pair:(y,s)+h • W h (y,s)=(y+h • (W h (y,s)).1,s):=by ext <;>simp [zero]
    simpa [K,pair] using e
  · intro s h hp y
    have e:=congrArg Prod.fst (revw h hp (y,s));simpa [F,K] using e
  · intro j jr
    obtain ⟨C,bc⟩:=jets j jr
    let A:E→L[ℝ](E×Θ):=(ContinuousLinearMap.id ℝ E).prod 0
    have ab:‖A‖≤1:=A.opNorm_le_bound zero_le_one (fun z=>by simp [A,Prod.norm_def])
    let P:(E×Θ)→L[ℝ]E:=ContinuousLinearMap.fst ℝ E Θ
    have pn:‖P‖≤1:=P.opNorm_le_bound zero_le_one (fun z=>by simp [P,Prod.norm_def])
    refine ⟨C,?_⟩
    intro s h x
    let B:=fun z:E=>W h ((0,s)+A z)
    have sb:ContDiff ℝ r B:=(wc h).comp (contDiff_const.add A.contDiff)
    have eqn:K s h=P ∘ B:=by funext z;simp [K,P,B,A]
    have raw:=bc h (ContinuousLinearMap.id ℝ (E×Θ)) ContinuousLinearMap.norm_id_le (A x+(0,s))
    simp only [ContinuousLinearMap.id_apply] at raw
    have smaller:=affine_jet_norm jr (W h) (wc h) A ab (0,s) x
    rw [eqn,P.iteratedFDeriv_comp_left sb.contDiffAt (by exact_mod_cast jr)]
    apply (P.norm_compContinuousMultilinearMap_le _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) pn).trans
    exact smaller.trans (by simpa only [add_comm] using raw)
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.uniform_parameter_inverse
