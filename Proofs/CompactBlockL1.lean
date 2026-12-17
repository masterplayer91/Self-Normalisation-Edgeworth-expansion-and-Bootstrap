import CompactBlockJet
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary FittedDensity BlockFourier

theorem compact_group_smooth {p G j:ℕ}(gp:0<G){b ρ α:ℝ}(bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)
    (m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ}(hp:0<h)
    (lo:∀i,α≤(m i:ℝ)*h^2)(gap:∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ):
    let ν:=fun i=>addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)
    let φ:=fun t:EV p=>∏i,charFun (ν i) t
    Integrable φ ∧ ContDiff ℝ j (𝓕 φ):=by
  intro ν φ
  letI(i:Fin G):IsProbabilityMeasure (groupLaw μ (m i) h):=groupProbability _ _ _
  letI(i:Fin G):IsProbabilityMeasure (ν i):=inferInstanceAs (IsProbabilityMeasure (addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)))
  let c:=((1-ρ^2)/(8*b^2))*α/4
  have cp:0<c:=by dsimp [c];apply div_pos _ (by norm_num);apply mul_pos _ ap;apply div_pos _ (by positivity);nlinarith only [mul_pos (sub_pos.mpr rr) (by linarith:0<1+ρ)]
  let i:Fin G:=⟨0,gp⟩
  have ip:(0<m i):=by
    by_contra! hn;have z:m i=0:=by omega
    have l:=lo i;rw [z] at l;norm_num at l;linarith
  have env(t):‖φ t‖≤heat c t:=by
    dsimp only [φ];rw [norm_prod,←prod_erase_mul _ _ (mem_univ i)]
    have one:=prod_le_one (s:=univ.erase i) (fun l _=>norm_nonneg (charFun (ν l) t)) (fun l _=>norm_charFun_le_one _)
    exact ((mul_le_mul_of_nonneg_right one (norm_nonneg _)).trans_eq (one_mul _)).trans (compact_group_envelope μ ip hp bp rp rr ap (lo i) gap t)
  have mf:Measurable φ:=by dsimp [φ];fun_prop (disch:=exact measurable_charFun)
  have inte(a:ℕ):Integrable (fun t:EV p=>‖t‖^a*‖φ t‖):=by
    apply (weighted_heat (E:=EV p) a c cp).1.mono' ((measurable_id.norm.pow_const a).mul mf.norm).aestronglyMeasurable
    filter_upwards with t;change ‖‖t‖^a*‖φ t‖‖≤_;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖t‖^a*‖φ t‖)]
    exact mul_le_mul_of_nonneg_left (env t) (by positivity)
  refine ⟨?_,Real.contDiff_fourierIntegral (N:=j) (fun a _=>inte a)⟩
  apply (integrable_norm_iff mf.aestronglyMeasurable).mp
  simpa using inte 0

theorem compact_block_L1 {p:ℕ}[NeZero p](j G:ℕ)(pg:p+1<G){b ρ α B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(Bp:0<B):
    ∃C:ℝ, ∀(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→h≤1→(∀i,α≤(m i:ℝ)*h^2)→(∀i,(m i:ℝ)*h^2≤1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ)→
      let ν:=fun i=>addNoise (groupLaw μ (m i) h) (compactNoise p) (4*Real.pi*h/b)
      let φ:=fun t:EV p=>∏i,charFun (ν i) t
      let f:=𝓕 φ
      Integrable φ ∧ ContDiff ℝ j f ∧ Integrable (fun z=>‖iteratedFDeriv ℝ j f z‖) ∧
                   (∫z,‖iteratedFDeriv ℝ j f z‖)≤C:=by
  obtain ⟨U,up,ub⟩:=compact_block_jets (p:=p) j 0 G (by omega) bp rp rr ap Bp
  obtain ⟨V,vp,vb⟩:=compact_block_jets (p:=p) j (p+1) G pg bp rp rr ap Bp
  refine ⟨((2:ℝ)^(p+1)*max U V)*(∫w:EV p,(1+‖w‖)^(-((p+1:ℕ):ℝ))),?_⟩
  intro m μ _ h hp h1 lo hi supp cent gap ν φ f
  have sm:=compact_group_smooth (j:=j) (by omega) bp rp rr ap m μ hp lo gap
  have small:=ub m μ hp h1 lo hi supp cent gap
  simp only [pow_zero,one_mul] at small
  have large:=vb m μ hp h1 lo hi supp cent gap
  refine ⟨sm.1,sm.2,?_⟩
  exact integrate_two_weights (Nat.lt_succ_self p) _ (sm.2.continuous_iteratedFDeriv (by simp)).norm.measurable (fun _=>norm_nonneg _) up vp small large
end SelfNormalized.OrdinaryCLT
