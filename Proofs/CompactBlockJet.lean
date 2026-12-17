import CompactBlockMoment
import EmpiricalLabelledL1
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary FittedDensity BlockFourier

/-- Compact Fourier noise at O(h): only a fixed, low-frequency annulus
enters. The size-independent bounds control the density's spatially weighted
derivatives for all prescribed fixed derivative orders. -/
theorem compact_block_jets {p:ℕ}[NeZero p](j k G:ℕ)(kg:k<G){b ρ α B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(Bp:0<B):
    ∃C:ℝ,0≤C ∧ ∀(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→h≤1→(∀i,α≤(m i:ℝ)*h^2)→(∀i,(m i:ℝ)*h^2≤1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ)→
      let ν:=fun i=>addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)
      let f:=𝓕 (fun t:EV p=>∏i,charFun (ν i) t)
      ∀z:EV p,‖z‖^k*‖iteratedFDeriv ℝ j f z‖≤C:=by
  let D(a:ℕ):=(2:ℝ)^(a-1)*(B^a*((sqrt p)^a*(p:ℝ)*((a.factorial:ℝ)*exp 1*(2*exp 1)))+
         (4*Real.pi/b)^a*(∫y:EV p,‖y‖^a ∂compactNoise p))
  have dp(a):0≤D a:=by dsimp [D];have z:=integral_nonneg (μ:=compactNoise p) (fun x:EV p=>pow_nonneg (norm_nonneg x) a);positivity
  let L:=∑a∈range (k+1),D a
  have l0:0≤L:=sum_nonneg (fun a _=>dp a)
  let c:=((1-ρ^2)/(8*b^2))*α/4
  have cp:0<c:=by dsimp [c];apply div_pos _ (by norm_num);apply mul_pos _ ap;apply div_pos _ (by positivity);nlinarith only [mul_pos (sub_pos.mpr rr) (by linarith:0<1+ρ)]
  let W:=fun v:EV p=>exp (-c*‖v‖^2)
  let C:=(2*Real.pi)^j*(2*j+2:ℝ)^k*∑a∈range (j+1) ×ˢ range (k+1),groupCost G a.2 L*∫v:EV p,‖v‖^a.1*W v
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro m μ _ h hp h1 lo hi supp cent gap ν f z
  letI(i:Fin G):IsProbabilityMeasure (groupLaw μ (m i) h):=groupProbability μ (m i) h
  have σ:|4*Real.pi*h/b|≤4*Real.pi/b:=by
    rw [abs_of_nonneg (by positivity)];exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) bp.le
  have moments(i:Fin G)(a:ℕ)(ak:a≤k):Integrable (fun x:EV p=>‖x‖^a) (ν i) ∧ (∫x,‖x‖^a ∂(ν i))≤L:=by
    obtain ⟨im,bo⟩:=supported_group_moments μ B Bp supp cent (m i) a (by simpa [abs_of_pos hp] using h1) (hi i)
    obtain ⟨ig,mg⟩:=any_noise_moment (groupLaw μ (m i) h) (compactNoise p) _ a (compactNoise_moment p a) im
    refine ⟨ig,mg.trans ((mul_le_mul_of_nonneg_left (add_le_add bo (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) σ a) (integral_nonneg fun x:EV p=>pow_nonneg (norm_nonneg x) a))) (by positivity)).trans ?_)⟩
    exact single_le_sum (s:=range (k+1)) (fun a _=>dp a) (mem_range.mpr (by omega))
  have pos(i:Fin G):0<m i:=by
    by_contra! hn
    have z:m i=0:=by omega
    have l:=lo i;rw [z] at l;norm_num at l;linarith
  have env(i:Fin G)(v:EV p):‖charFun (ν i) v‖≤W v:=compact_group_envelope μ (pos i) hp bp rp rr ap (lo i) gap v
  exact (actual_blocks_density_shift (r:=j) kg ν L l0 (fun i a ak=>(moments i a ak).1) (fun i a ak=>(moments i a ak).2) W env (fun a _=>(weighted_heat (E:=EV p) a c cp).1) z).trans (le_max_left ..)

end SelfNormalized.OrdinaryCLT
