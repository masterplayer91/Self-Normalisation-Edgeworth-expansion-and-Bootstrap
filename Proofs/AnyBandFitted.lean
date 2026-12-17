import AnyBandImage
import ImplicitCoverageChart
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped FourierTransform RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open FittedDensity ShapeInverse PositiveScalar
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
/-- Uniform C^r bound for the *fitted-event probability itself*, at arbitrarily large
frozen offsets, with no assumptions on a density, probability jets, charts, or Jacobians.
The fit acts in physical coordinates; r=12 gives the derivatives used by a four-row jet. -/
theorem fitted_block_probability (order:ℕ) {p:ℕ}[NeZero p](r G:ℕ)(rpos:1≤r)(gN:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)
    (g:EV p→EV p)(gd:ContDiff ℝ (r+1:ℕ) g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ, ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^order)
      let Λ:=(sumGroups ν).map (fun x=>(2*Real.pi)⁻¹ • x)
      ∀(U:Set (EV p)),MeasurableSet U→∀(a:EV p)(T:S→L[ℝ](EV p)),‖T‖≤1→
      ∀(e:ℝ),|e|≤δ→∀(A:(EV p)×S→L[ℝ](EV p)),‖A‖≤1→(∀z,A (z,0)=e • z)→
      let H:=fun s=>Λ.real {y | (y+T s)-g (a+A (y+T s,s))∈U}
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ ∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K:=by
  obtain ⟨K,J,Jp,charts⟩:=implicit_coverage_chart (S:=S) (by omega : 1≤r+1) g gd L lip M R δ M0 dp bound cut sm
  obtain ⟨C,prop⟩:=actual_moving_block (S:=S) order r G rpos gN bp rp rr ap zp B0 M0 Jp
  refine ⟨C,?_⟩
  intro n m μ _ h hp hs ml mh Db supp cent gap ν Λ U um a T tp e ep A aa ax H
  let Φ:=fun q:(EV p)×S=>(q.1-T q.2)+K e (a+A q)
  obtain ⟨fd,inj,nz,img,dis,jet⟩:=(charts e ep).2 a T tp A aa ax
  have tl:LipschitzWith 1 T:=T.lipschitz.weaken (by exact_mod_cast tp)
  have regular:=prop n m μ hp hs ml mh Db supp cent gap U um Φ fd jet (fun s=>(inj s).injOn) nz T tl dis
  have eqH:H=(fun s=>Λ.real ((fun z=>Φ (z,s)) '' U)):=by
    funext s;rw [img s U];rfl
  rw [eqH];exact regular
end SelfNormalized.EmpiricalOrdinary.AnyBand
