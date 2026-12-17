import OperatorFitRegions
import ParamEmpiricalReservoirContinuation
import ParameterSlices
import EmpiricalReservoirContinuation
import OpPhysicalFittedBlock
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_empirical_reservoir_continuation {p k d:ℕ}[NeZero k](F:Frame p k d)(K0 W:ℝ)
    (r N G:ℕ)(rp':1≤r)(gN:k+1<G){b ρ α τ:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)
    (g0:(EV k)×Θ→EV k)(sd:ContDiff ℝ (r+1:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃K D:ℝ, ∀(t:Θ)(D₀:EV k→L[ℝ](EV k)),‖D₀‖≤1→let g:=fun x:EV k=>g0 (x,t); ∀(n nobs:ℕ)[NeZero nobs](z:Rows nobs p){eps:ℝ}(shift:V p),
      goodSample F K0 W b ((n:ℝ)^9) ρ eps z→eps≤1→‖shift‖≤W→
      ∀(m:Fin G→ℕ){h:ℝ},0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*(sqrt k*b)≤(n:ℝ)^9→
      let μ:=centeredLiftLaw F (keptRows K0 z shift)
      let laws:=fun i=>groupLaw μ (m i) h
      let ν:=fun i=>noised (laws i) (τ/(n:ℝ)^8)
      let P:=sumGroups laws
      let Λ:=sumGroups ν
      ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀(u:Fin N→ℝ)(a:EV k)(T:S→L[ℝ](EV k)),‖T‖≤1→∀(e:ℝ),|e|≤δ→2*|e|≤1→
      ∀(A:(EV k)×S→L[ℝ](EV k)),‖A‖≤1→(∀z,A (z,0)=e • D₀ z)→
      let U:=fun s:S=>{y|∀j,q j ((y+T s)-g (a+A (y+T s,s)))≤u j}
      let H:=fun s=>Λ.real (U s)
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ (∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K) ∧
      ∀s,|P.real (U s)-H s|≤D/(n:ℝ)^7:=by
  obtain ⟨B,bp0,props⟩:=uniform_retained_centered_lift F K0 W
  have kk:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have sp:0<sqrt k*b:=mul_pos (sqrt_pos.mpr kk) bp
  obtain ⟨K,D,go⟩:=operator_physical_fitted_continuation (S:=S) r N G rp' gN sp rp rr ap zp (show 0<B+1 by linarith) g0 sd L gl M R δ M0 dp bound cut sm cert
  refine ⟨K,D,?_⟩
  intro t D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut t
  have gd:=sec.1
  have lip:=sec.2.1
  intro n nobs _ z eps shift good es sw m h hp hs ml mh band μ laws ν P Λ
  obtain ⟨supp,mean,gap⟩:=props nobs z shift good es sw
  apply go t D₀ dn n m μ hp hs ml mh band _ mean gap
  filter_upwards [supp] with y hy
  intro j
  linarith [hy j]
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_empirical_reservoir_continuation
