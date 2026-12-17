import EmpiricalLabelledDensity
open MeasureTheory ProbabilityTheory Finset Real
open scoped FourierTransform BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open PositiveScalar

/-- From the unweighted and degree-K spatial bounds, with no dependence on the
derivative order except through the two constants. -/
theorem integrate_two_weights {p K:ℕ}(kp:p<K)(f:EV p→ℝ)(mf:Measurable f)(non:∀w,0≤f w)
    {A C:ℝ}(a0:0≤A)(c0:0≤C)(small:∀w,f w≤A)(large:∀w,‖w‖^K*f w≤C):
    Integrable f ∧ (∫w,f w)≤((2:ℝ)^K*max A C)*(∫ w:EV p,(1+‖w‖)^(-(K:ℝ))):=by
  let L:=(2:ℝ)^K*max A C
  have weighted(w:EV p):(1+‖w‖)^K*f w≤L:=by
    rcases le_total ‖w‖ 1 with lo|lo
    · exact (mul_le_mul (pow_le_pow_left₀ (by positivity:0≤1+‖w‖) (by linarith:1+‖w‖≤2) _) (small w) (non _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_max_left A C) (by positivity))
    · have b:1+‖w‖≤2*‖w‖:=by linarith
      have t:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity:0≤1+‖w‖) b K) (non w)
      rw [mul_pow,mul_assoc] at t
      exact t.trans (mul_le_mul_of_nonneg_left ((large w).trans (le_max_right A C)) (by positivity))
  have maj(w:EV p):f w≤L*(1+‖w‖)^(-(K:ℝ)):=by
    rw [rpow_neg (by positivity),rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact weighted w
  have iw:Integrable (fun w:EV p=>(1+‖w‖)^(-(K:ℝ))):=by apply integrable_one_add_norm;simpa [EV] using (show (p:ℝ)<K by exact_mod_cast kp)
  have ifn:Integrable f:= (iw.const_mul L).mono' mf.aestronglyMeasurable (ae_of_all _ fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (non w)];exact maj w)
  exact ⟨ifn,(integral_mono ifn (iw.const_mul L) maj).trans_eq (integral_const_mul _ _)⟩

/-- Uniform L¹ norm for every physical derivative of the Fourier density of
the independent, bounded-component labelled rows plus genuine Gaussian noise. -/
theorem labelled_L1 {p:ℕ}[NeZero p](r G:ℕ)(g:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B):
    ∃C:ℝ, ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^5→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^5→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^4)
      let f:=𝓕 (fun t=>∏i,charFun (ν i) t)
      ContDiff ℝ (r:ℕ) f ∧ Integrable (fun w=>‖iteratedFDeriv ℝ r f w‖) ∧
      (∫w,‖iteratedFDeriv ℝ r f w‖)≤C:=by
  obtain ⟨A,Ap,pa⟩:=labelled_pointwise (p:=p) r 0 G (by omega) bp rp rr ap zp B0
  obtain ⟨C,Cp,pc⟩:=labelled_pointwise (p:=p) r (p+1) G g bp rp rr ap zp B0
  obtain ⟨D,Dp,pd⟩:=uniform_group_weight p r bp rp rr ap zp
  refine ⟨((2:ℝ)^(p+1)*max A C)*(∫w:EV p,(1+‖w‖)^(-((p+1:ℕ):ℝ))),?_⟩
  intro n m μ inst h hp hs ml mu Db supp cent gap ν f
  let i:Fin G:=⟨0,by omega⟩
  let F:=fun t:EV p=>∏j,charFun (ν j) t
  letI pi(j:Fin G):IsProbabilityMeasure (ν j):=by
    letI gi:IsProbabilityMeasure (groupLaw μ (m j) h):=groupProbability μ (m j) h
    apply isProbabilityMeasure_map;exact (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+(τ/(n:ℝ)^4) • z.2)).aemeasurable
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
end SelfNormalized.EmpiricalOrdinary
