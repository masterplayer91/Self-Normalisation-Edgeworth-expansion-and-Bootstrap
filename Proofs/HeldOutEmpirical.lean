import ReservoirPartition
import EmpiricalReservoirContinuation
import CenteredLiftReservoir
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter
variable {I:Type*}[Fintype I]
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]

/-- Common-index empirical retained rows, centered in lift coordinates. A single
uniform pair of constants handles every observed support, sample size, frozen
offset, generating law and label count satisfying the verified goodSample event. -/
theorem heldout_empirical_continuation {p k d:ℕ}[NeZero k](F:Frame p k d)(K0 W:ℝ)
    (r N G:ℕ)(rp':1≤r)(gN:k+1<G){b ρ α τ:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)
    (g:EV k→EV k)(gd:ContDiff ℝ (r+1:ℕ) g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K D:ℝ, ∀(n nobs:ℕ)[NeZero nobs](z:Rows nobs p){eps:ℝ}(shift:V p),
      goodSample F K0 W b ((n:ℝ)^9) ρ eps z→eps≤1→‖shift‖≤W→
      ∀{h:ℝ},0<h→(n:ℝ)*h^2=1→α*(n:ℝ)≤(Fintype.card I:ℝ)→G≤Fintype.card I→Fintype.card I≤n→2*(sqrt k*b)≤(n:ℝ)^9→
      let μ:=centeredLiftLaw F (keptRows K0 z shift)
      let P:=finiteGroup I μ h
      let Λ:=noised P (sqrt G*(τ/(n:ℝ)^8))
      ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀(u:Fin N→ℝ)(a:EV k)(T:S→L[ℝ](EV k)),‖T‖≤1→∀(e:ℝ),|e|≤δ→2*|e|≤1→
      ∀(A:(EV k)×S→L[ℝ](EV k)),‖A‖≤1→(∀z,A (z,0)=e • z)→
      let U:=fun s:S=>{y|∀j,q j ((y+T s)-g (a+A (y+T s,s)))≤u j}
      let H:=fun s=>Λ.real (U s)
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ (∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K) ∧
      ∀s,|P.real (U s)-H s|≤D/(n:ℝ)^7:=by
  have gp:0<G:=by omega
  let rat:=α/(2*G)
  have ratp:0<rat:=by dsimp [rat];positivity
  obtain ⟨K,D,go⟩:=empirical_reservoir_continuation (S:=S) F K0 W r N G rp' gN bp rp rr ratp zp g gd L lip M R δ M0 dp bound cut sm
  refine ⟨K,D,?_⟩
  intro n nobs _ z eps shift good es sw h hp hs lower large upper band μ P Λ
  obtain ⟨m,ms,hi,lo⟩:=balanced_groups gp large
  have ml(i):rat*(n:ℝ)≤(m i:ℝ):=by
    calc rat*(n:ℝ)=(α*(n:ℝ))/(2*(G:ℝ)):=by dsimp [rat];ring
         _≤(Fintype.card I:ℝ)/(2*G):=div_le_div_of_nonneg_right lower (by positivity)
         _≤_:=lo i
  have result:=go n nobs z shift good es sw m hp hs ml (fun i=>(hi i).trans upper) band
  let laws:=fun i=>groupLaw μ (m i) h
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability μ (m i) h
  have eqp:P=sumGroups laws:=join_groups I μ h m ms
  have eqs:Λ=sumGroups (fun i=>noised (laws i) (τ/(n:ℝ)^8)):=by
    change noised P _=_
    rw [eqp,group_gaussian_coupling laws (τ/(n:ℝ)^8) (by positivity)]
  dsimp only [laws] at eqp eqs
  rw [eqp,eqs]
  exact result
end SelfNormalized.EmpiricalOrdinary.AnyBand
