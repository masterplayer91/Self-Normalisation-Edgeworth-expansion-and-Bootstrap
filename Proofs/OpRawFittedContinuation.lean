import OperatorFitRegions
import ParamRawFittedContinuation
import ParameterSlices
import RawFittedContinuation
import OpDeepFittedError
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open ShapeInverse PositiveScalar
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_fitted_continuation {p:ℕ}[NeZero p](r N G:ℕ)(rp':1≤r)(gN:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)
    (g0:(EV p)×Θ→EV p)(sd:ContDiff ℝ (r+1:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃K D:ℝ, ∀(t:Θ)(D₀:EV p→L[ℝ](EV p)),‖D₀‖≤1→let g:=fun x:EV p=>g0 (x,t); ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^9→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^9→‖charFun μ w‖≤ρ)→
      let c:=(2*Real.pi)⁻¹
      let laws:=fun i=>groupLaw μ (m i) h
      let ν:=fun i=>noised (laws i) (τ/(n:ℝ)^8)
      let P:=(sumGroups laws).map (fun x=>c • x)
      let Λ:=(sumGroups ν).map (fun x=>c • x)
      ∀(q:Fin N→(EV p→L[ℝ]ℝ))(v:Fin N→EV p),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀(u:Fin N→ℝ)(a:EV p)(T:S→L[ℝ](EV p)),‖T‖≤1→∀(e:ℝ),|e|≤δ→2*|e|≤1→
      ∀(A:(EV p)×S→L[ℝ](EV p)),‖A‖≤1→(∀z,A (z,0)=e • D₀ z)→
      let U:=fun s:S=>{y|∀j,q j ((y+T s)-g (a+A (y+T s,s)))≤u j}
      let H:=fun s=>Λ.real (U s)
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ (∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K) ∧
      ∀s,|P.real (U s)-H s|≤D/(n:ℝ)^7:=by
  have sd2:ContDiff ℝ (2:ℕ) g0:=sd.of_le (by exact_mod_cast (by omega : 2≤r+1))
  obtain ⟨J,_,err⟩:=operator_deep_fitted_error 8 G gN bp rp rr ap zp B0 g0 sd2 L gl M R δ M0 dp bound cut sm (cert.lower (by omega))
  obtain ⟨K,fits⟩:=operator_fitted_block_probability (S:=S) 8 r G rp' gN bp rp rr ap zp B0 g0 sd L gl M R δ M0 dp bound cut sm cert
  let c:=(2*Real.pi)⁻¹
  let E:=∫z:EV p,‖z‖^7 ∂gaussianVec p
  let D:=E+(N:ℝ)*(3*J*((1+(L:ℝ))*c*(Real.sqrt G*τ)))
  refine ⟨K,D,?_⟩
  intro t D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut t
  have gd:=sec.1
  have lip:=sec.2.1
  intro n m μ _ h hp hs ml mh Db supp cent gap _ laws ν P Λ q v qn vn qv u a T tp e ep es A aa ax U H
  let C:={z:EV p|∀j,q j z≤u j}
  have cm:MeasurableSet C:=by
    dsimp only [C];rw [setOf_forall];exact MeasurableSet.iInter (fun j=>measurableSet_le (q j).continuous.measurable measurable_const)
  have moment:=fits t D₀ dn n m μ hp hs ml mh Db supp cent gap C cm a T tp e ep A aa ax
  refine ⟨moment.1,moment.2.1,moment.2.2,?_⟩
  intro s
  have unif:=err t D₀ dn n m μ hp hs ml mh Db supp cent gap N 7 (a+A (T s,s)) e ep es q v qn vn qv (fun j=>u j-q j (T s))
  have eqn:=operator_constraints q u g a (T s) s A D₀ e ax
  change |P.real (U s)-Λ.real (U s)|≤_
  change U s=_ at eqn
  rw [eqn];apply unif.trans_eq
  have nn:(n:ℝ)≠0:=by intro z;rw [z] at hs;norm_num at hs
  dsimp only [D,E,c];field_simp;ring
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_fitted_continuation
