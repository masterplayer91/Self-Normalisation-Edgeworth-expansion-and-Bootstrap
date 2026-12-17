import OperatorFitRegions
import ParamDeepFittedError
import ParameterSlices
import DeepFittedError
import OpDeepFittedCDF
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open PositiveScalar
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_deep_fitted_error (order:ℕ){p:ℕ}[NeZero p](G:ℕ)(gN:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)
    (g0:(EV p)×Θ→EV p)(sd:ContDiff ℝ (2:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (2:ℕ) δ):
    ∃K:ℝ, 0≤ K ∧ ∀(t:Θ)(D₀:EV p→L[ℝ](EV p)),‖D₀‖≤1→let g:=fun x:EV p=>g0 (x,t); ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let c:=(2*Real.pi)⁻¹
      let laws:=fun i=>groupLaw μ (m i) h
      let ν:=fun i=>noised (laws i) (τ/(n:ℝ)^order)
      let P:=(sumGroups laws).map (fun x=>c • x)
      let Λ:=(sumGroups ν).map (fun x=>c • x)
      ∀(N k:ℕ)(a:EV p)(e:ℝ), |e|≤δ→2*|e|≤1→
      ∀(q:Fin N→(EV p→L[ℝ]ℝ))(v:Fin N→EV p),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀u:Fin N→ℝ,let U:={x|∀j,q j (x-g (a+e • D₀ x))≤u j}
        |P.real U-Λ.real U|≤(∫z:EV p,‖z‖^k ∂gaussianVec p)/(n:ℝ)^k +
           (N:ℝ)*(3*K*((1+(L:ℝ))*c*(Real.sqrt G*(τ/(n:ℝ)^order))*(n:ℝ))):=by
  obtain ⟨K,kp,reg⟩:=operator_deep_fitted_cdfs order G gN bp rp rr ap zp B0 g0 sd L gl M R δ M0 dp bound cut sm cert
  refine ⟨K,kp,?_⟩
  intro tPar D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut tPar
  have gd:=sec.1
  have lip:=sec.2.1
  intro n m μ _ h hp hs ml mh Db supp cent gap c laws ν P Λ N k a e ep es q v qn vn qv u U
  have np:0<n:=by
    by_contra! hn
    have z:n=0:=by omega
    subst n;norm_num at hs
  have gp:0<G:=by omega
  let σ:=τ/(n:ℝ)^order
  have sp:0<σ:=by dsimp [σ];positivity
  have cp:0<c:=by dsimp [c];positivity
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability μ (m i) h
  have geq:sumGroups ν=noised (sumGroups laws) (Real.sqrt G*σ):=group_gaussian_coupling laws σ sp.le
  let f:=fun x:EV p=>x-g (a+e • D₀ x)
  have fl:LipschitzWith (1+L) f:=operator_residual g L lip a D₀ dn e (by linarith)
  have smooth(j:Fin N)(r t:ℝ):|((noised (sumGroups laws) (Real.sqrt G*σ)).map (fun y=>c • y)).real {z|q j (f z)≤r}-
      ((noised (sumGroups laws) (Real.sqrt G*σ)).map (fun y=>c • y)).real {z|q j (f z)≤t}|≤K*|r-t|:=by
    rw [←geq];exact reg tPar D₀ dn n m μ hp hs ml mh Db supp cent gap a e ep es (q j) (v j) (vn j) (qv j) r t
  have val:=coupled_faces (sumGroups laws) n k np (Real.sqrt G*σ) c (by positivity) cp f (1+L) (by positivity) fl q qn u K kp smooth
  rw [←geq,Fintype.card_fin] at val
  exact val
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_deep_fitted_error
