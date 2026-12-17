import SelfNormalized.Section827PopMixMoment
import SelfNormalized.Section827PopMixLocal
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem mixArm_int (P:RowLaw p) (n:ℕ) (z:RankPlane p):
    Integrable (fun x=>mixArm (lin n z x) (quad n z x)) (P:Measure (Fin p→ℝ)):=
  (integrable_const (1:ℝ)).mono' (mixArm_meas n z).aestronglyMeasurable
    (ae_of_all _ fun _=>mixArm_le ..)

variable [NeZero p]
theorem mixCubic_int (hm:momentBound P 6 M) (n:ℕ) (z:RankPlane p):
    Integrable (fun x=>oddSymbol (lin n z x) (quad n z x)*mixArm (lin n z x) (quad n z x))
      (P:Measure (Fin p→ℝ)):=by
  have l:=lin_meas n z
  have q:=quad_meas n z
  have r:=div_nonneg (zero_le_one.trans (freqAmp_ge z)) (sqrt_nonneg (n:ℝ))
  refine (mix_integral_bound hm r (by decide:3≤6)
    (Measurable.mul (by unfold oddSymbol;fun_prop) (mixArm_meas n z)) ?_).1
  intro x
  obtain ⟨s,t⟩:=low_slots x z n
  have nn:=rowAmp_nn x
  have fe:=freqAmp_ge z
  rw [norm_mul,←mul_div_right_comm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mixArm_le ..)).trans
    ((odd_price s t).trans (mul_le_mul_of_nonneg_right (by norm_num [jetConstant]) (by positivity)))

theorem mixQuartic_int (hm:momentBound P 6 M) (n:ℕ) (z:RankPlane p):
    Integrable (fun x=>evenSymbol 1 (lin n z x) (quad n z x)*mixArm (lin n z x) (quad n z x))
      (P:Measure (Fin p→ℝ)):=by
  have l:=lin_meas n z
  have q:=quad_meas n z
  have r:=div_nonneg (zero_le_one.trans (freqAmp_ge z)) (sqrt_nonneg (n:ℝ))
  refine (mix_integral_bound hm r (by decide:4≤6)
    (Measurable.mul (by unfold evenSymbol;fun_prop) (mixArm_meas n z)) ?_).1
  intro x
  obtain ⟨s,_⟩:=low_slots x z n
  rw [norm_mul,←mul_div_right_comm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mixArm_le ..)).trans
    ((mix_even_price s _).trans (le_mul_of_one_le_left (by positivity) jet_one))

#print axioms mixCubic_int
#print axioms mixQuartic_int
end SelfNormalized.TwoRunBounds.Pop
end
