import SelfNormalized.Section829MomentBound
import SelfNormalized.Section829Window

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

abbrev Mode (n p:ℕ):=NumSpace p→Rows n p→ℂ
def recover (g:Mode n p) (x:Rows n p):ℝ:=(∫z,rawWave z x*g z x).re

structure BandMode (g:Mode n p) (i:ℕ):Prop where
  meas : Measurable (fun y:Rows n p×NumSpace p=>g y.2 y.1)
  stop : ∀z, (n:ℝ)^4<‖z‖ → ∀x, g z x=0
  lip : ∀z,SampleLip (g z) ((n:ℝ)^i)

variable {g:Mode n p} {u:Rows n p→ℝ}
omit [NeZero p] [NeZero n] in
theorem BandMode.freq (h:BandMode g i) (x:Rows n p):
    Integrable (fun z=>rawWave z x*g z x) volume:=by
  have fm:Measurable (fun z=>g z x):=h.meas.comp (measurable_const.prodMk measurable_id)
  have zm:Measurable (fun z=>rawWave z x):=by unfold rawWave lin;fun_prop
  have ig:Integrable ((freqSet p ((n:ℝ)^4)).indicator (fun _=>(n:ℝ)^i)) volume:=
    (integrable_indicator_iff (freq_meas p _)).mpr
      (integrableOn_const.mpr (Or.inr (freq_compact p _).measure_lt_top))
  refine ig.mono' (zm.mul fm).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul,rawWave,Complex.norm_exp_ofReal_mul_I,one_mul]
  by_cases hz:z∈freqSet p ((n:ℝ)^4)
  · rw [indicator_of_mem hz];exact (h.lip z).bd x
  rw [indicator_of_not_mem hz,h.stop z (lt_of_not_ge hz) x,norm_zero]

def meanMode (P:RowLaw p) (u:Rows n p→ℝ) (g:Mode n p) (z:NumSpace p):ℂ:=
  ∫x,(u x:ℂ)*rawWave z x*g z x ∂sample P n

omit [NeZero p] [NeZero n] in
theorem BandMode.swap (h:BandMode g i) (um:Measurable u) (ui:Integrable u (sample P n)):
    Integrable (fun x=>u x*recover g x) (sample P n) ∧
    Integrable (meanMode P u g) volume ∧
    (∫x,u x*recover g x ∂sample P n)=(∫z,meanMode P u g z).re:=by
  let F:=fun (x:Rows n p) (z:NumSpace p)=>(u x:ℂ)*rawWave z x*g z x
  have m:Measurable (Function.uncurry F):=by
    unfold Function.uncurry F
    refine Measurable.mul ?_ h.meas
    unfold rawWave lin rawFeature;fun_prop
  have ig:Integrable ((freqSet p ((n:ℝ)^4)).indicator (fun _=>(n:ℝ)^i)) volume:=
    (integrable_indicator_iff (freq_meas p _)).mpr
      (integrableOn_const.mpr (Or.inr (freq_compact p _).measure_lt_top))
  have j:Integrable (Function.uncurry F) ((sample P n).prod volume):=by
    refine (ui.norm.mul_prod ig).mono' m.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [Function.uncurry,F,norm_mul,rawWave,Complex.norm_exp_ofReal_mul_I,
      mul_one,Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hz:y.2∈freqSet p ((n:ℝ)^4)
    · rw [indicator_of_mem hz];exact (h.lip _).bd _
    rw [indicator_of_not_mem hz,h.stop _ (lt_of_not_ge hz) _,norm_zero]
  have eq:(fun x=>u x*recover g x)=(fun x=>(∫z,F x z).re):=by
    funext x
    simp only [F,mul_assoc,integral_const_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,recover]
  rw [eq]
  refine ⟨j.integral_prod_left.re,j.integral_prod_right,?_⟩
  exact (integral_re j.integral_prod_left).trans (congrArg Complex.re (integral_integral_swap j))

#print axioms BandMode.swap

end SelfNormalized.TwoRunBounds.Pop
end
