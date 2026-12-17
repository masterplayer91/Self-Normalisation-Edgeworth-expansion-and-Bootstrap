import AnyBandPoint
import EmpiricalLabelledL1
open MeasureTheory ProbabilityTheory Finset Real
open scoped FourierTransform BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open FittedDensity PositiveScalar
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
/-- Uniform L¹ norm for every physical derivative of the Fourier density of
the independent, bounded-component labelled rows plus genuine Gaussian noise. -/
theorem labelled_L1 (order:ℕ) {p:ℕ}[NeZero p](r G:ℕ)(g:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B):
    ∃C:ℝ, ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^order)
      let f:=𝓕 (fun t=>∏i,charFun (ν i) t)
      ContDiff ℝ (r:ℕ) f ∧ Integrable (fun w=>‖iteratedFDeriv ℝ r f w‖) ∧
      (∫w,‖iteratedFDeriv ℝ r f w‖)≤C:=by
  obtain ⟨A,Ap,pa⟩:=labelled_pointwise (p:=p) order r 0 G (by omega) bp rp rr ap zp B0
  obtain ⟨C,Cp,pc⟩:=labelled_pointwise (p:=p) order r (p+1) G g bp rp rr ap zp B0
  obtain ⟨D,Dp,pd⟩:=uniform_group_weight order p r bp rp rr ap zp
  refine ⟨((2:ℝ)^(p+1)*max A C)*(∫w:EV p,(1+‖w‖)^(-((p+1:ℕ):ℝ))),?_⟩
  intro n m μ inst h hp hs ml mu Db supp cent gap ν f
  let i:Fin G:=⟨0,by omega⟩
  let F:=fun t:EV p=>∏j,charFun (ν j) t
  letI pi(j:Fin G):IsProbabilityMeasure (ν j):=by
    letI gi:IsProbabilityMeasure (groupLaw μ (m j) h):=groupProbability μ (m j) h
    apply isProbabilityMeasure_map;exact (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+(τ/(n:ℝ)^order) • z.2)).aemeasurable
  have norm(v:EV p):‖F v‖≤D*bandWeight p r v:=by
    dsimp [F];rw [norm_prod,←Finset.prod_erase_mul _ _ (mem_univ i)]
    apply (mul_le_mul_of_nonneg_right (Finset.prod_le_one (fun j _=>norm_nonneg (charFun (ν j) v)) (fun j _=>norm_charFun_le_one _)) (norm_nonneg (charFun (ν i) v))).trans
    rw [one_mul];exact pd n (m i) μ hp hs (ml i) Db gap v
  have mF:Measurable F:=by dsimp [F];fun_prop (disch:=exact measurable_charFun)
  have sm:ContDiff ℝ (r:ℕ) f:=by
    apply Real.contDiff_fourierIntegral
    intro a ar
    have ar':a≤r:=by exact_mod_cast ar
    have ij:= (integrable_band_weight p r a ar').const_mul D
    apply ij.mono' ((measurable_id.norm.pow_const a).mul mF.norm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (norm x) (pow_nonneg (norm_nonneg _) a)
  have zer:=pa n m μ hp hs ml mu Db supp cent gap
  simp only [pow_zero,one_mul] at zer
  have ord:=pc n m μ hp hs ml mu Db supp cent gap
  exact ⟨sm,integrate_two_weights (Nat.lt_succ_self p) _ (sm.continuous_iteratedFDeriv (by simp)).norm.measurable
    (fun _=>norm_nonneg _) Ap Cp zer ord⟩
end SelfNormalized.EmpiricalOrdinary.AnyBand
