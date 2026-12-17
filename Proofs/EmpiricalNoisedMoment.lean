import EmpiricalSupportedMoment
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open PositiveScalar

theorem gaussianEuclidMoment {p:ℕ}[NeZero p](k:ℕ):
    Integrable (fun x:EV p=>‖x‖^k) (gaussianVec p):=by
  have scalar:Integrable (fun t:ℝ=>|t|^k) normalRef:=by
    simpa only [rpow_natCast] using SharpArbitraryMarks.gaussian_real_power (q:=(k:ℝ)) (by positivity)
  have i1:Integrable (fun t:ℝ=>(1+|t|)^k) normalRef:=by
    have i:(Integrable (fun t:ℝ=>(2:ℝ)^(k-1)*(1+|t|^k)) normalRef):=((integrable_const 1).add scalar).const_mul _
    apply i.mono' (by fun_prop:Measurable (fun t:ℝ=>(1+|t|)^k)).aestronglyMeasurable
    filter_upwards with t;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(1+|t|)^k)]
    simpa only [one_pow] using add_pow_le (by norm_num:0≤(1:ℝ)) (abs_nonneg t) k
  let P:=Measure.pi (fun _:Fin p=>normalRef)
  have inorm(x:Fin p→ℝ):‖(coeffs p).symm x‖^k≤(sqrt p)^k*∑i,(1+|x i|)^k:=
    euclid_pow_dominant ((coeffs p).symm x) k
  have ij(i:Fin p):Integrable (fun x:Fin p→ℝ=>(1+|x i|)^k) P:=((EmpiricalMoments.projection_preserves _ i).integrable_comp i1.aestronglyMeasurable).mpr i1
  have iq:Integrable (fun x:Fin p→ℝ=>(sqrt p)^k*∑i,(1+|x i|)^k) P:=(integrable_finset_sum _ fun i _=>ij i).const_mul _
  apply (integrable_map_measure (continuous_norm.pow k).aestronglyMeasurable (coeffs p).symm.measurable.aemeasurable).mpr
  apply iq.mono' (((coeffs p).symm.measurable.norm.pow_const k).aestronglyMeasurable)
  filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) k)];exact inorm x

theorem noised_moment {p:ℕ}[NeZero p](ν:Measure (EV p))[IsProbabilityMeasure ν](σ:ℝ)(k:ℕ)
    (parent:Integrable (fun y:EV p=>‖y‖^k) ν):
    Integrable (fun y:EV p=>‖y‖^k) (noised ν σ) ∧
    (∫y:EV p,‖y‖^k ∂noised ν σ)≤(2:ℝ)^(k-1)*
      ((∫y:EV p,‖y‖^k ∂ν)+|σ|^k*(∫y:EV p,‖y‖^k ∂gaussianVec p)):=by
  let γ:=gaussianVec p
  let P:=ν.prod γ
  let f:=fun z:EV p×EV p=>z.1+σ • z.2
  have mf:Measurable f:=by dsimp [f];fun_prop
  have ip:MeasurePreserving Prod.fst P ν:=⟨measurable_fst,by simp [P,γ]⟩
  have iq:MeasurePreserving Prod.snd P γ:=⟨measurable_snd,by simp [P,γ]⟩
  have iA:Integrable (fun z:EV p×EV p=>‖z.1‖^k) P:=(ip.integrable_comp parent.aestronglyMeasurable).mpr parent
  have iB:Integrable (fun z:EV p×EV p=>‖z.2‖^k) P:=(iq.integrable_comp (gaussianEuclidMoment _).aestronglyMeasurable).mpr (gaussianEuclidMoment _)
  let g:=fun z:EV p×EV p=>(2:ℝ)^(k-1)*(‖z.1‖^k+|σ|^k*‖z.2‖^k)
  have ig:Integrable g P:=(iA.add (iB.const_mul _)).const_mul _
  have bound(z:EV p×EV p):‖f z‖^k≤g z:=by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z.1 (σ • z.2)) k).trans
    simpa only [g,norm_smul,Real.norm_eq_abs,mul_pow] using add_pow_le (norm_nonneg z.1) (norm_nonneg (σ • z.2)) k
  have it:Integrable (fun z=>‖f z‖^k) P:=ig.mono' (mf.norm.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) k)];exact bound z)
  refine ⟨(integrable_map_measure (continuous_norm.pow k).aestronglyMeasurable mf.aemeasurable).2 it,?_⟩
  change (∫x:EV p,‖x‖^k ∂P.map f)≤_
  rw [integral_map mf.aemeasurable (continuous_norm.pow k).aestronglyMeasurable]
  apply (integral_mono it ig bound).trans_eq
  dsimp only [g];rw [integral_const_mul,integral_add iA (iB.const_mul _),integral_const_mul]
  simp only [P,γ,integral_fun_fst (fun y:EV p=>‖y‖^k),integral_fun_snd (fun y:EV p=>‖y‖^k),measureReal_univ_eq_one,one_smul]

end SelfNormalized.EmpiricalOrdinary
