import OperatorFitRegions
import ParamDeepFittedCDF
import ParameterSlices
import DeepFittedCDF
import OpAnyBandFitted
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open ShapeInverse
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_deep_fitted_cdfs (order:ℕ){p:ℕ}[NeZero p](G:ℕ)(gN:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)
    (g0:(EV p)×Θ→EV p)(sd:ContDiff ℝ (2:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (2:ℕ) δ):
    ∃K:ℝ,0≤K ∧ ∀(t:Θ)(D₀:EV p→L[ℝ](EV p)),‖D₀‖≤1→let g:=fun x:EV p=>g0 (x,t); ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^order)
      let Λ:=(sumGroups ν).map (fun x=>(2*Real.pi)⁻¹ • x)
      ∀(a:EV p)(e:ℝ),|e|≤δ→2*|e|≤1→∀(q:EV p→L[ℝ]ℝ)(v:EV p),‖v‖≤1→q v=1→
      ∀u t:ℝ, |Λ.real {x |q (x-g (a+e • D₀ x))≤u}-Λ.real {x |q (x-g (a+e • D₀ x))≤t}|≤K*|u-t|:=by
  obtain ⟨C,fits⟩:=operator_fitted_block_probability (S:=EV p) order 1 G (by omega) gN bp rp rr ap zp B0 g0 sd L gl M R δ M0 dp bound cut sm cert
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro t D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut t
  have gd:=sec.1
  have lip:=sec.2.1
  intro n m μ _ h hp hs ml mh D supp cent gap ν Λ a e ep small q v vn qv
  let A:=D₀.comp (e • (ContinuousLinearMap.fst ℝ (EV p) (EV p) - ContinuousLinearMap.snd ℝ (EV p) (EV p)))
  have Ae:=operator_difference D₀ dn e small
  apply scalar_face_lip Λ (fun x=>x-g (a+e • D₀ x)) q v vn qv C
  intro u H
  let U:={z:EV p|q z≤u}
  have um:MeasurableSet U:=measurableSet_le q.continuous.measurable measurable_const
  have data:=fits t D₀ dn n m μ hp hs ml mh D supp cent gap U um a (ContinuousLinearMap.id ℝ (EV p)) ContinuousLinearMap.norm_id_le e ep A Ae.1 Ae.2.1
  let H':=fun s=>Λ.real {y |(y+s)-g (a+A (y+s,s))∈U}
  have eqn:H'=H:=by
    funext s;apply congrArg Λ.real;ext y
    change q (y+s-g (a+A (y+s,s)))≤u↔q (y-g (a+e • D₀ y)+s)≤u
    rw [Ae.2.2 y s];congr 2;abel
  have dd:ContDiff ℝ (1:ℕ) H':=data.2.1
  have bd(s):‖iteratedFDeriv ℝ 1 H' s‖≤C:=data.2.2 s 1 (by omega)
  rw [eqn] at dd bd;exact ⟨dd,bd⟩
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_deep_fitted_cdfs
