import AnyBandDensity
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped FourierTransform RealInnerProductSpace ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open FittedDensity ShapeInverse PositiveScalar
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
/-- Uniform finite-order derivatives of the actual probabilities of fitted Borel images
for genuine Gaussian-regularized iid Euclidean lift blocks, uniform over chart,
observed parent law, region, translations and sample/group sizes. -/
theorem actual_moving_block (order:ℕ) {p:ℕ}[NeZero p](r G:ℕ)(rpos:1≤r)(g:p+1<G){b ρ α τ B D L:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)(Dp:0≤D)(Lp:1≤L):
    ∃K:ℝ, ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^order)
      let Λ:=(sumGroups ν).map (fun x=>(2*Real.pi)⁻¹ • x)
      ∀(A:Set (EV p)),MeasurableSet A→∀(Φ:(EV p)×S→(EV p)),ContDiff ℝ (r+1:ℕ) Φ →
      (∀q (i:ℕ), 1 ≤ i → i ≤ r+1 → ‖iteratedFDeriv ℝ i Φ q‖≤L) →
      (∀s,InjOn (fun z=>Φ (z,s)) A) → (∀z s,(fderiv ℝ (fun x=>Φ (x,s)) z).det≠0) →
      ∀(T:S→(EV p)),LipschitzWith 1 T → (∀z s,‖(z-T s)-Φ (z,s)‖≤D) →
      let H:=fun s=>Λ.real ((fun z=>Φ (z,s)) '' A)
      (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ ∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤K:=by
  obtain ⟨C,Cp,den⟩:=labelled_real_density order r G g bp rp rr ap zp B0
  have kd:Module.finrank ℝ (EV p)<p+1:=by simp [EV]
  obtain ⟨K,reg⟩:=uniform_image_probability (S:=S) (volume:Measure (EV p)) r (p+1) rpos kd D C L Dp Cp Lp
  refine ⟨K,?_⟩
  intro n m μ _ h hp hs ml mh Db supp cent gap ν Λ A am Φ fd fb inj nz T tl dis H
  obtain ⟨d,dd,dp,di,norm,eqn,bd⟩:=den n m μ hp hs ml mh Db supp cent gap
  have eqH:H=fun s=>∫z in (fun x=>Φ (x,s)) '' A,d z:=by
    funext s
    exact eqn _ (am.image_of_continuousOn_injOn ((fd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) (inj s))
  rw [eqH]
  exact reg A am d dd dp di norm.le bd Φ fd fb inj nz T tl dis
end SelfNormalized.EmpiricalOrdinary.AnyBand
