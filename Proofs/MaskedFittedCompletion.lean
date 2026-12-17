import FrozenMaskProbability
import FiniteContinuation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalTwoBands
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]

/-- Frozen rows may determine the entire offset and the motion of the fit. -/
structure FrozenFit (S:Type)[NormedAddCommGroup S][NormedSpace ℝ S](k N:ℕ)(δ:ℝ) where
  u : Fin N→ℝ
  a : EV k
  T : S→L[ℝ](EV k)
  A : (EV k)×S→L[ℝ](EV k)
  e : ℝ
  tp : ‖T‖≤1
  aa : ‖A‖≤1
  ep : |e|≤δ
  es : 2*|e|≤1
  ax : ∀z,A (z,0)=e • z

def FrozenFit.region {k N:ℕ}{δ:ℝ}(F:FrozenFit S k N δ)(g:EV k→EV k)(q:Fin N→(EV k→L[ℝ]ℝ))(s:S):Set (EV k):=
    {y|∀j,q j ((y+F.T s)-g (F.a+F.A (y+F.T s,s)))≤F.u j}

theorem FrozenFit.region_meas {k N:ℕ}{δ:ℝ}(F:FrozenFit S k N δ)(g:EV k→EV k)(cg:Continuous g)(q:Fin N→(EV k→L[ℝ]ℝ))(s:S):
    MeasurableSet (F.region g q s):=by
  unfold region;rw [setOf_forall];apply MeasurableSet.iInter;intro j
  apply measurableSet_le _ measurable_const;apply Continuous.measurable;fun_prop

/-- Conditional on the actual binary mask of the common empirical indices, the held-out
experiment admits a uniform C^r continuation. The arbitrary complementary indices are
integrated exactly. The approximation is uniform in s and every frozen fit in the family. -/
theorem masked_fitted_continuation {p k d:ℕ}[NeZero k](F:Frame p k d)(K0 W:ℝ)
    (r N G:ℕ)(rp':1≤r)(gN:k+1<G){b ρ α τ:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)
    (g:EV k→EV k)(gd:ContDiff ℝ (r+1:ℕ) g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K D:ℝ, ∀(n nobs m:ℕ)[NeZero nobs](z:Rows nobs p){eps:ℝ}(shift:V p),
      goodSample F K0 W b ((n:ℝ)^9) ρ eps z→eps≤1→‖shift‖≤W→
      ∀(mask:Fin m→Bool){h:ℝ},0<h→(n:ℝ)*h^2=1→α*(n:ℝ)≤(Fintype.card (active mask):ℝ)→
      G≤Fintype.card (active mask)→Fintype.card (active mask)≤n→2*(sqrt k*b)≤(n:ℝ)^9→
      ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀U:(inactive mask→Fin nobs)→FrozenFit S k N δ,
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
  obtain ⟨K,D,go⟩:=empirical_reservoir_continuation (S:=S) F K0 W r N G rp' gN bp rp rr leg zp g gd L lip M R δ M0 dp bound cut sm
  refine ⟨K,D,?_⟩
  intro n nobs m _ z eps shift good es sw mask h hp hs lower large upper band q v qn vn qv U μ H₀ P Rest Λ H orig
  obtain ⟨sizes,tot,hi,lo⟩:=balanced_groups (by omega : 0<G) large
  have ml(i):α/(2*G)*(n:ℝ)≤(sizes i:ℝ):=by
    calc _=(α*n)/(2*G):=by ring
         _≤(Fintype.card (active mask):ℝ)/(2*G):=div_le_div_of_nonneg_right lower (by positivity)
         _≤_:=lo i
  have th:=go n nobs z shift good es sw sizes hp hs ml (fun i=>(hi i).trans upper) band q v qn vn qv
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
