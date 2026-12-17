import CompactGroupEnvelope
import EmpiricalSupportedMoment
import WeightedHeat
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary FittedDensity BlockFourier
theorem any_noise_moment {p:ℕ}[NeZero p](ν Q:Measure (EV p))[IsProbabilityMeasure ν][IsProbabilityMeasure Q](σ:ℝ)(k:ℕ)
    (noise:Integrable (fun y:EV p=>‖y‖^k) Q)(parent:Integrable (fun y:EV p=>‖y‖^k) ν):
    Integrable (fun y:EV p=>‖y‖^k) (addNoise ν Q σ) ∧
    (∫y:EV p,‖y‖^k ∂addNoise ν Q σ)≤(2:ℝ)^(k-1)*
      ((∫y:EV p,‖y‖^k ∂ν)+|σ|^k*(∫y:EV p,‖y‖^k ∂Q)):=by
  let γ:=Q
  let P:=ν.prod γ
  let f:=fun z:EV p×EV p=>z.1+σ • z.2
  have mf:Measurable f:=by dsimp [f];fun_prop
  have ip:MeasurePreserving Prod.fst P ν:=⟨measurable_fst,by simp [P,γ]⟩
  have iq:MeasurePreserving Prod.snd P γ:=⟨measurable_snd,by simp [P,γ]⟩
  have iA:Integrable (fun z:EV p×EV p=>‖z.1‖^k) P:=(ip.integrable_comp parent.aestronglyMeasurable).mpr parent
  have iB:Integrable (fun z:EV p×EV p=>‖z.2‖^k) P:=(iq.integrable_comp noise.aestronglyMeasurable).mpr noise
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


end SelfNormalized.OrdinaryCLT
