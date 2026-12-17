import AnyBandWeight
import EmpiricalNoisedMoment
import EmpiricalSupportedMoment
open MeasureTheory ProbabilityTheory Finset Real
open scoped FourierTransform BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open FittedDensity PositiveScalar
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
/-- Weighted derivative bound for the actual labelled bounded-component groups,
uniform over all allowed parent laws and n, at the finite empirical cutoff n⁵. -/
theorem labelled_pointwise (order:ℕ) {p:ℕ}[NeZero p](r K G:ℕ)(g:K<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B):
    ∃C:ℝ,0≤C ∧ ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→ (∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^order)
      ∀w:EV p,‖w‖^K*‖iteratedFDeriv ℝ r (𝓕 (fun t=>∏i,charFun (ν i) t)) w‖≤C:=by
  let E(a:ℕ):=(2:ℝ)^(a-1)*(B^a*((sqrt p)^a*(p:ℝ)*((a.factorial:ℝ)*exp 1*(2*exp 1)))+
        τ^a*(∫y:EV p,‖y‖^a ∂gaussianVec p))
  let L:=∑a ∈ range (K+1),E a
  have epos(a):0≤E a:=by dsimp [E];have i:=integral_nonneg (μ:=gaussianVec p) (fun x:EV p=>(pow_nonneg (norm_nonneg x) a));positivity
  have leL(a:ℕ)(aK:a≤K):E a≤L:=single_le_sum (s:=range (K+1)) (fun j _=>epos j) (mem_range.mpr (by omega))
  obtain ⟨D,df⟩:=labelled_density_weight order p r K G g bp rp rr ap zp
  let C:=(2*Real.pi)^r*(2*r+2:ℝ)^K*∑j ∈ range (r+1) ×ˢ range (K+1),groupCost G j.2 L*D
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro n m μ inst h hp hs mlow mhigh Db supp cent gap ν w
  have np:n≠0:=by intro h0;subst n;norm_num at hs
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr np
  have habs:|h|≤1:=by rw [abs_of_pos hp];nlinarith only [hs,mul_le_mul_of_nonneg_right n1 (sq_nonneg h),hp.le,sq_nonneg (h-1)]
  have rate(i):((m i:ℕ):ℝ)*h^2≤1:=by rw [←hs];exact mul_le_mul_of_nonneg_right (by exact_mod_cast mhigh i) (sq_nonneg _)
  have σ:|τ/(n:ℝ)^order|≤τ:=by rw [abs_of_pos (div_pos zp (by positivity))];exact div_le_self zp.le (one_le_pow₀ n1)
  have im(i:Fin G)(a:ℕ):Integrable (fun x:EV p=>‖x‖^a) (ν i) ∧
      (∫x:EV p,‖x‖^a ∂ν i)≤E a:=by
    letI:IsProbabilityMeasure (groupLaw μ (m i) h):=groupProbability μ (m i) h
    obtain ⟨igr,bgr⟩:=supported_group_moments μ B B0 supp cent (m i) a habs (rate i)
    obtain ⟨inu,bnu⟩:=noised_moment (groupLaw μ (m i) h) (τ/(n:ℝ)^order) a igr
    refine ⟨inu,bnu.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add bgr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) σ _) (integral_nonneg (fun y=>by positivity)))
  exact (df n m μ hp hs mlow Db gap L (sum_nonneg fun a _=>epos a)
    (fun i a _=>(im i a).1) (fun i a aK=>(im i a).2.trans (leL a aK)) w).trans (le_max_left C 0)

end SelfNormalized.EmpiricalOrdinary.AnyBand
