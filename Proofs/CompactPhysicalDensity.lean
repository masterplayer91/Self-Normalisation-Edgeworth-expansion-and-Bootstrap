import CompactBlockL1
import PositiveFourierDensity
import PhysicalDensityTransfer
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary

/-- The actual normalized iid-block sum with bounded Fourier-support jitter at
scale h has a physical probability density with uniform spatial derivative L1 norm.
The generating law may be atomic. Set j=3 for Berry–Esseen row replacement. -/
theorem compact_physical_density {p:ℕ}[NeZero p](j G:ℕ)(pg:p+1<G){b ρ α B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(Bp:0<B):
    ∃C:ℝ, ∀(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→h≤1→(∀i,α≤(m i:ℝ)*h^2)→(∀i,(m i:ℝ)*h^2≤1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ)→
      let ν:=fun i=>addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)
      let P:=sumGroups ν
      let f:=𝓕 (charFun P)
      let c:=(2*Real.pi)⁻¹
      let g:=fun x:EV p=>c^p*(f (c • x)).re
      (∀z,0≤g z) ∧ ContDiff ℝ j g ∧ (∀A:Set (EV p),MeasurableSet A→P.real A=∫x in A,g x) ∧
      Integrable (fun x=>‖iteratedFDeriv ℝ j g x‖) ∧ (∫x,‖iteratedFDeriv ℝ j g x‖)≤C:=by
  obtain ⟨C,main⟩:=compact_block_L1 (p:=p) j G pg bp rp rr ap Bp
  obtain ⟨_,ord0⟩:=compact_block_L1 (p:=p) 0 G pg bp rp rr ap Bp
  refine ⟨C,?_⟩
  intro m μ _ h hp h1 lo hi supp cent gap ν P f c g
  letI(i:Fin G):IsProbabilityMeasure (groupLaw μ (m i) h):=groupProbability _ _ _
  letI(i:Fin G):IsProbabilityMeasure (ν i):=inferInstanceAs (IsProbabilityMeasure (addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)))
  letI:IsProbabilityMeasure P:=sumGroupsProb _
  have ID:charFun P=fun t=>∏i,charFun (ν i) t:=funext (sumGroups_char ν)
  have a:=main m μ hp h1 lo hi supp cent gap
  have b0:=ord0 m μ hp h1 lo hi supp cent gap
  dsimp only at a b0
  rw [←ID] at a b0
  have ic:Integrable (charFun P):=a.1
  have fc:ContDiff ℝ j f:=a.2.1
  have id:Integrable (fun x=>‖f x‖):=by simpa only [norm_iteratedFDeriv_zero] using b0.2.2.1
  let d:=fun x:EV p=>(f x).re
  have ds:ContDiff ℝ j d:=Complex.reCLM.contDiff.comp fc
  have dd:Integrable d:=id.mono' ds.continuous.aestronglyMeasurable (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact Complex.abs_re_le_norm _)
  have po(x):0≤d x ∧ f x=(d x:ℂ):=positive_inverse P ic x
  have imp:=inverse_law P d ds.continuous.measurable (fun x=>(po x).1) dd ic (fun x=>(po x).2)
  have eqn(A:Set (EV p))(ma:MeasurableSet A):(P.map (fun x=>c • x)).real A=∫x in A,d x:=RealDensitySet _ _ _ (fun x=>(po x).1) dd imp A ma
  have cmb(x):‖iteratedFDeriv ℝ j d x‖≤‖iteratedFDeriv ℝ j f x‖:=real_jet_bound fc le_rfl x
  have im:Integrable (fun x=>‖iteratedFDeriv ℝ j d x‖):=a.2.2.1.mono' (ds.continuous_iteratedFDeriv (by simp)).norm.aestronglyMeasurable (ae_of_all _ fun x=>by simpa using cmb x)
  have cp:0<c:=by dsimp [c];positivity
  have c1:c≤1:=by dsimp [c];rw [inv_le_one₀ (by positivity)];linarith [Real.two_le_pi]
  have pr:=physical_density_transfer P c cp c1 d (fun x=>(po x).1) ds eqn im
  exact ⟨pr.1,pr.2.1,pr.2.2.1,pr.2.2.2.1,pr.2.2.2.2.trans ((integral_mono im a.2.2.1 cmb).trans a.2.2.2)⟩
end SelfNormalized.OrdinaryCLT
