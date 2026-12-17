import EmpiricalLabelledShift
open MeasureTheory ProbabilityTheory Real
open scoped FourierTransform RealInnerProductSpace ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open FittedDensity

/-- A nonnegative real Fourier inverse of an integrable characteristic function
is the density of the genuine law in the fixed Fourier coordinate convention. -/
theorem inverse_law {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ]
    (d:EV p→ℝ)(md:Measurable d)(pos:∀x,0≤d x)(int:Integrable d)
    (ic:Integrable (charFun μ))(eqd:∀x,𝓕 (charFun μ) x=(d x:ℂ)):
    μ.map (fun x=>(2*Real.pi)⁻¹ • x) = volume.withDensity (fun x=>ENNReal.ofReal (d x)):=by
  let σ:=(2*Real.pi)⁻¹
  let ν:=volume.withDensity (fun x=>ENNReal.ofReal (d x))
  letI:IsFiniteMeasure ν:=isFiniteMeasure_withDensity ((lintegral_ofReal_le_lintegral_enorm d).trans_lt int.2).ne
  letI:IsProbabilityMeasure (μ.map (fun x=>σ • x)):=isProbabilityMeasure_map (by fun_prop:Measurable (fun x:EV p=>σ • x)).aemeasurable
  change μ.map (fun x=>σ • x)=ν
  have itd:Integrable (𝓕 (charFun μ)):=int.ofReal.congr (ae_of_all _ fun x=>(eqd x).symm)
  have cont:Continuous (charFun μ):= (block_charFun_derivatives μ 0 (by intro j hj;have : j=0:=by omega
                                                                        subst j;simp)).1.continuous
  apply Measure.ext_of_charFun;funext t
  have inv:=ic.fourier_inversion itd (cont.continuousAt (x:=σ • t))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_eq'] at inv
  rw [charFun_map_smul,←inv,charFun_apply]
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae;filter_upwards with x
  rw [ENNReal.toReal_ofReal (pos _),eqd,inner_neg_right,real_inner_smul_right]
  dsimp only [σ]
  have sc:-2*Real.pi*(-((2*Real.pi)⁻¹*⟪x,t⟫))=⟪x,t⟫:=by field_simp [Real.pi_ne_zero]
  rw [sc,Complex.real_smul,smul_eq_mul,mul_comm]

/-- Identification of the Gaussian-regularized sum's probability density. The
sole L1 input on the computed density is furnished by labelled_L1 at r=0. -/
theorem density_noised_sum {p G:ℕ}(laws:Fin G→Measure (EV p))[∀i,IsProbabilityMeasure (laws i)]
    {σ:ℝ}(sp:0<σ)(gp:0<G):
    let ν:=fun i=>noised (laws i) σ
    let φ:=fun t:EV p=>∏i,charFun (ν i) t
    let f:=𝓕 φ
    Integrable (fun v=>‖f v‖)→
    (sumGroups ν).map (fun x=>(2*Real.pi)⁻¹ • x)=volume.withDensity (fun x=>ENNReal.ofReal (f x).re):=by
  intro ν φ f fi
  let S:=sumGroups ν
  letI pn(i:Fin G):IsProbabilityMeasure (ν i):=isProbabilityMeasure_map (by fun_prop:Measurable (fun z:EV p×EV p=>z.1+σ • z.2)).aemeasurable
  have icId:charFun S=φ:=funext (sumGroups_char ν)
  let j:Fin G:=⟨0,gp⟩
  have e(v:EV p):‖charFun S v‖≤Real.exp (-(σ^2/2)*‖v‖^2):=by
    rw [icId];dsimp only [φ];rw [norm_prod,←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have q:=(Finset.prod_le_one (s:=Finset.univ.erase j) (fun i _=>norm_nonneg (charFun (ν i) v)) (fun i _=>norm_charFun_le_one _))
    apply (mul_le_mul_of_nonneg_right q (norm_nonneg _)).trans
    rw [one_mul];dsimp only [ν];rw [noised_transform,norm_mul]
    apply (mul_le_mul_of_nonneg_right (norm_charFun_le_one (μ:=laws j) v) (norm_nonneg _)).trans_eq
    rw [one_mul,Complex.norm_exp,norm_smul,Real.norm_eq_abs,abs_of_pos sp];congr 1
    rw [show -(↑(σ*‖v‖):ℂ)^2/2=((-((σ*‖v‖)^2)/2:ℝ):ℂ) by push_cast <;> rfl,Complex.ofReal_re];ring
  have mc(a:ℕ)(ha:a≤0):Integrable (fun x:EV p=>‖x‖^a) S:=by
    have z:a=0:=by omega
    subst a;simp
  have cc:Continuous (charFun S):=(FittedDensity.block_charFun_derivatives S 0 mc).1.continuous
  have hG:Integrable (fun v:EV p=>Real.exp (-(σ^2/2)*‖v‖^2)):=by
    have H:= (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=EV p) (b:=((σ^2/2:ℝ):ℂ)) (by exact_mod_cast (show 0<σ^2/2 by positivity)) 0 (0:EV p)).norm
    simpa [Complex.norm_exp,←Complex.ofReal_pow] using H
  have inC:Integrable (charFun S):=hG.mono' cc.aestronglyMeasurable (ae_of_all _ e)
  have cf:Continuous f:=by
    apply (Real.contDiff_fourierIntegral (N:=0) _).continuous
    intro j hj;have zj:j=0:=by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast hj)
    subst j;simpa only [pow_zero,one_mul,←icId] using inC.norm
  have prop(x):f x= ((f x).re:ℂ) ∧ 0≤(f x).re:=by
    have H:=labelled_heat laws sp gp x
    change f x=_ at H
    rw [H];simp only [←Complex.ofReal_mul,Complex.ofReal_re];refine ⟨trivial,mul_nonneg (rpow_nonneg (by positivity) _) ?_⟩
    exact integral_nonneg (fun y=>(exp_pos _).le)
  have int:Integrable (fun x=>(f x).re):=fi.mono' (Complex.continuous_re.comp cf).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact Complex.abs_re_le_norm _)
  exact inverse_law S _ (Complex.continuous_re.comp cf).measurable (fun x=>(prop x).2) int inC (fun x=>by rw [icId];exact (prop x).1)

end SelfNormalized.EmpiricalOrdinary
