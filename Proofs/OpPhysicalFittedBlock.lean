import OperatorFitRegions
import ParamPhysicalFittedBlock
import ParameterSlices
import PhysicalFittedBlock
import OpRawFittedContinuation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open ShapeInverse PositiveScalar
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_physical_fitted_continuation {p:ℕ}[NeZero p](r N G:ℕ)(rp':1≤r)(gN:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)
    (g0:(EV p)×Θ→EV p)(sd:ContDiff ℝ (r+1:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃K D:ℝ, ∀(t:Θ)(D₀:EV p→L[ℝ](EV p)),‖D₀‖≤1→let g:=fun x:EV p=>g0 (x,t); ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^9→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^9→‖charFun μ w‖≤ρ)→
      let laws:=fun i=>groupLaw μ (m i) h
      let ν:=fun i=>noised (laws i) (τ/(n:ℝ)^8)
      let P:=sumGroups laws
      let Λ:=sumGroups ν
      ∀(q:Fin N→(EV p→L[ℝ]ℝ))(v:Fin N→EV p),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀(u:Fin N→ℝ)(a:EV p)(T:S→L[ℝ](EV p)),‖T‖≤1→∀(e:ℝ),|e|≤δ→2*|e|≤1→
      ∀(A:(EV p)×S→L[ℝ](EV p)),‖A‖≤1→(∀z,A (z,0)=e • D₀ z)→
      let U:=fun s:S=>{y|∀j,q j ((y+T s)-g (a+A (y+T s,s)))≤u j}
      let H:=fun s=>Λ.real (U s)
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ (∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K) ∧
      ∀s,|P.real (U s)-H s|≤D/(n:ℝ)^7:=by
  let c:=(2*Real.pi)⁻¹
  have cp:0<c:=by dsimp [c];positivity
  have c1:c≤1:=by
    dsimp [c];rw [inv_le_one₀ (by positivity)];linarith [Real.two_le_pi]
  let f0:=fun x:(EV p)×Θ=>c • g0 (c⁻¹ • x)
  have sh:=scaled_output g0 (r+1) sd L gl M R c cp bound cut
  have sm':δ*((L:ℝ)+c*M)≤1/2:=by
    apply le_trans _ sm
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_of_le_one_left M0 c1) _) dp.le
  obtain ⟨K,D,th⟩:=operator_fitted_continuation (S:=S) r N G rp' gN bp rp rr ap zp B0 f0 sh.1 L sh.2.1 (c*M) (c*R) δ (mul_nonneg cp.le M0) dp sh.2.2.1 sh.2.2.2.1 sm' (cert.scale c cp)
  refine ⟨K,D,?_⟩
  intro t D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut t
  have gd:=sec.1
  have lip:=sec.2.1
  intro n m μ _ h hp hs ml mh Db supp cent gap laws ν P Λ q v qn vn qv u a T tp e ep es A aa ax U H
  let f:=fun x:EV p=>c • g (c⁻¹ • x)
  have sf:=scaled_fit g (r+1) gd L lip M R c cp sec.2.2.1 sec.2.2.2
  have fe: (fun x:EV p=>f0 (x,c • t))=f:=by funext x;change c • g0 (c⁻¹ • x,c⁻¹ • (c • t))=_;simp [smul_smul,cp.ne',f,g]
  let Q:=normalized_spatial c A
  have qb:=operator_normalized_spatial c cp c1 A aa D₀ e ax
  have nt:‖c • T‖≤1:=by
    apply (c • T).opNorm_le_bound zero_le_one;intro x
    change ‖c • T x‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp]
    exact mul_le_mul c1 ((T.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right tp (norm_nonneg x))) (norm_nonneg _) zero_le_one
  have data:=th (c • t) D₀ dn n m μ hp hs ml mh Db supp cent gap q v qn vn qv (fun i=>c*u i) (c • a) (c • T) nt e ep es Q qb.1 qb.2.1
  have fev(x:EV p):f0 (x,c • t)=f x:=congrFun fe x
  simp only [fev] at data
  let B':=fun s=>{z|∀j,q j (z+c • (T s)-f (c • a+Q (z+c • (T s),s)))≤c*u j}
  let H':=fun s=>(Λ.map (fun y=>c • y)).real (B' s)
  have seteq (M:Measure (EV p)) (s:S): (M.map (fun y=>c • y)).real (B' s)=M.real (U s):=
    normalized_map_event M q u c cp f g sf.1.continuous sf.2.2.2.2 a (T s) A Q s qb.2.2
  have heq:H'=H:=funext (seteq Λ)
  have a1:∀s,0≤H' s ∧ H' s≤1:=data.1
  have a2:ContDiff ℝ r H':=data.2.1
  have a3:∀s (j:ℕ),j≤r→‖iteratedFDeriv ℝ j H' s‖≤K:=data.2.2.1
  rw [heq] at a1 a2 a3
  refine ⟨a1,a2,a3,?_⟩
  intro s
  have ab:|(P.map (fun y=>c • y)).real (B' s)-(Λ.map (fun y=>c • y)).real (B' s)|≤D/(n:ℝ)^7:=data.2.2.2 s
  simpa only [seteq] using ab
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_physical_fitted_continuation
