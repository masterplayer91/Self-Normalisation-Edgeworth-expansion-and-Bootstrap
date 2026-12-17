import OperatorFitRegions
import ParamMaskedFittedCompletion
import ParameterSlices
import MaskedFittedCompletion
import OpEmpiricalReservoirContinuation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalTwoBands
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_masked_fitted_continuation {p k d:ℕ}[NeZero k](F:Frame p k d)(K0 W:ℝ)
    (r N G:ℕ)(rp':1≤r)(gN:k+1<G){b ρ α τ:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)
    (g0:(EV k)×Θ→EV k)(sd:ContDiff ℝ (r+1:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃K D:ℝ, ∀(t:Θ)(D₀:EV k→L[ℝ](EV k)),‖D₀‖≤1→let g:=fun x:EV k=>g0 (x,t); ∀(n nobs m:ℕ)[NeZero nobs](z:Rows nobs p){eps:ℝ}(shift:V p),
      goodSample F K0 W b ((n:ℝ)^9) ρ eps z→eps≤1→‖shift‖≤W→
      ∀(mask:Fin m→Bool){h:ℝ},0<h→(n:ℝ)*h^2=1→α*(n:ℝ)≤(Fintype.card (active mask):ℝ)→
      G≤Fintype.card (active mask)→Fintype.card (active mask)≤n→2*(sqrt k*b)≤(n:ℝ)^9→
      ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀U:(inactive mask→Fin nobs)→OperatorFrozenFit S k N D₀ δ,
      let μ:=keptRows K0 z shift
      let H₀:=conditioned (fun _:Fin m=>indexLaw nobs) (fun _=>keptIndices K0 z) mask
      let P:=finiteGroup (active mask) (centeredLiftLaw F μ) h
      let Rest:=Measure.pi fun _:inactive mask=>restLaw K0 z
      let Λ:=noised P (sqrt G*(τ/(n:ℝ)^8))
      let H:=fun s:S=>∫w,Λ.real ((U w).region g q s) ∂Rest
      let original:=fun s:S=>H₀.real {idx|h • ∑i:active mask,centeredLift F μ (z (idx i)+shift)∈(U (fun i:inactive mask=>idx i)).region g q s}
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ (∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K) ∧
      ∀s,|original s-H s|≤D/(n:ℝ)^7:=by
  have gp:0<(G:ℝ):=by exact_mod_cast (by omega : 0<G)
  have leg:0<α/(2*G):=by positivity
  obtain ⟨K,D,go⟩:=operator_empirical_reservoir_continuation (S:=S) F K0 W r N G rp' gN bp rp rr leg zp g0 sd L gl M R δ M0 dp bound cut sm cert
  refine ⟨K,D,?_⟩
  intro t D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut t
  have gd:=sec.1
  have lip:=sec.2.1
  intro n nobs m _ z eps shift good es sw mask h hp hs lower large upper band q v qn vn qv U μ H₀ P Rest Λ H orig
  obtain ⟨sizes,tot,hi,lo⟩:=balanced_groups (by omega : 0<G) large
  have ml(i):α/(2*G)*(n:ℝ)≤(sizes i:ℝ):=by
    calc _=(α*n)/(2*G):=by ring
         _≤(Fintype.card (active mask):ℝ)/(2*G):=div_le_div_of_nonneg_right lower (by positivity)
         _≤_:=lo i
  have th:=go t D₀ dn n nobs z shift good es sw sizes hp hs ml (fun i=>(hi i).trans upper) band q v qn vn qv
  let V:=centeredLiftLaw F μ
  let laws:=fun i=>groupLaw V (sizes i) h
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability _ _ _
  letI:IsProbabilityMeasure Rest:=Measure.pi.instIsProbabilityMeasure _
  have eqp:P=sumGroups laws:=join_groups (active mask) V h sizes tot
  have eqs:Λ=sumGroups (fun i=>noised (laws i) (τ/(n:ℝ)^8)):=by
    change noised P _=_
    rw [eqp,group_gaussian_coupling laws (τ/(n:ℝ)^8) (by positivity)]
  let X:=fun w s=>P.real ((U w).region g q s)
  let Y:=fun w s=>Λ.real ((U w).region g q s)
  have leaf(w):(∀s,0≤Y w s ∧ Y w s≤1) ∧ ContDiff ℝ r (Y w) ∧ (∀s j,j≤r→‖iteratedFDeriv ℝ j (Y w) s‖≤K) ∧ ∀s,|X w s-Y w s|≤D/(n:ℝ)^7:=by
    dsimp only [X,Y];rw [eqp,eqs]
    let v:=U w
    exact th v.u v.a v.T v.tp v.e v.ep v.es v.A v.aa v.ax
  have mix:=average_continuation Rest r X Y K (D/(n:ℝ)^7) (fun w=>(leaf w).1) (fun w=>(leaf w).2.1) (fun w=>(leaf w).2.2.1) (fun w=>(leaf w).2.2.2)
  refine ⟨mix.1,mix.2.1,mix.2.2.1,?_⟩
  intro s
  have id:orig s=∫w,X w s ∂Rest:=frozen_mask_probability F K0 z shift mask h (fun w=>(U w).region g q s) (fun w=>(U w).region_meas g gd.continuous q s)
  rw [id];exact mix.2.2.2 s
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_masked_fitted_continuation
