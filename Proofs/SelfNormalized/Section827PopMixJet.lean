import SelfNormalized.Section827PopMixInt
import SelfNormalized.Section827PopMixPairInt
import SelfNormalized.Section827PopMixPair
import SelfNormalized.Section827PopPolynomial
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem mixDelta_meas (n:ℕ) (z:RankPlane p):
    Measurable (fun x=>mixDelta (lin n z x) (quad n z x)):=by
  have l:=lin_meas n z
  have q:=quad_meas n z
  have a:=mixArm_meas n z
  unfold mixDelta;fun_prop

theorem mix_flip (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    mixture P n (flipNum z)=mixture P n z:=by
  simp only [mixture,mixArm,lin_flip,rowNormal,neg_sq]
  rfl

variable [NeZero p]

theorem mean_mixDelta (std:standardRows P) (hm:momentBound P 6 M) (n:ℕ) (z:RankPlane p):
    (∫x,mixDelta (lin n z x) (quad n z x) ∂(P:Measure (Fin p→ℝ)))=actual P n z-mixture P n z:=by
  obtain ⟨li,lz⟩:=lin_center std (third_of_six P M hm) n z
  have l:=lin_meas n z
  have q:=quad_meas n z
  let f:=fun x=>Complex.exp (↑(lin n z x+quad n z x)*Complex.I)
  let g:=fun x=>mixArm (lin n z x) (quad n z x)
  have fi:Integrable f (P:Measure (Fin p→ℝ)):=(integrable_const (1:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold f;fun_prop))
    (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le)
  have gi:Integrable g (P:Measure (Fin p→ℝ)):=mixArm_int P n z
  have ki:Integrable (fun x=>f x-g x) (P:Measure (Fin p→ℝ)):=fi.sub gi
  change (∫x,f x-g x-(lin n z x:ℂ)*Complex.I ∂(P:Measure (Fin p→ℝ)))=_
  rw [integral_sub ki (show Integrable (fun x=>(lin n z x:ℂ)*Complex.I) (P:Measure (Fin p→ℝ)) from li.ofReal.mul_const _),integral_sub fi gi,integral_mul_const,integral_complex_ofReal,lz,Complex.ofReal_zero,zero_mul,sub_zero]
  rfl

theorem mix_jet (std:standardRows P) (hm:momentBound P 6 M) (n:ℕ) (z:RankPlane p):
    JetPair (mixBudget P) (freqAmp z/√(n:ℝ))
      (actual P n z-mixture P n z) (actual P n (flipNum z)-mixture P n z)
      (mixCubic P n z) (mixQuartic P n z):=by
  have l:=lin_meas n z
  have q:=quad_meas n z
  have rn:=div_nonneg (zero_le_one.trans (freqAmp_ge z)) (sqrt_nonneg (n:ℝ))
  have mc:Measurable (fun x=>oddSymbol (lin n z x) (quad n z x)*mixArm (lin n z x) (quad n z x)):=
    Measurable.mul (by unfold oddSymbol;fun_prop) (mixArm_meas n z)
  have mq:Measurable (fun x=>evenSymbol 1 (lin n z x) (quad n z x)*mixArm (lin n z x) (quad n z x)):=
    Measurable.mul (by unfold evenSymbol;fun_prop) (mixArm_meas n z)
  have e:=pair_int hm rn (mixDelta_meas n z) (mixDelta_meas n (flipNum z)) mc mq
    (mixQuartic_int hm n z) (fun x=>by
      rw [lin_flip,←mul_div_right_comm]
      exact mix_pair (low_slots x z n).1 (low_slots x z n).2)
  dsimp only at e
  rw [mean_mixDelta std hm,mean_mixDelta std hm,mix_flip] at e
  exact e

#print axioms mix_jet
end SelfNormalized.TwoRunBounds.Pop
end
