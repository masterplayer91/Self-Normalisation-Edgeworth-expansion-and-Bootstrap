import SelfNormalized.Section827PopMoments
import SelfNormalized.Section827PopScalar
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]
def price (P:RowLaw p):=80*(size P)^3

theorem price_nn (hm:momentBound P 3 M):0≤price P:=by
  have h:0≤size P:=zero_le_one.trans (size1 hm)
  unfold price;positivity

/-- Absolute third-order cost of replacing one joint row. The quadratic slot
only needs the 3/2-power Taylor inequality, so no fourth moment is used here. -/
theorem local_price (std:standardRows P) (hm:momentBound P 3 M) (n:ℕ) (z:RankPlane p):
    ‖actual P n z-base P n z‖≤price P*(freqAmp z/√(n:ℝ))^3:=by
  let μ:Measure (Fin p→ℝ):=P
  let r:=freqAmp z/√(n:ℝ)
  let A:=fun x=>1-lin n z x^2/2
  let B:=fun x=>lin n z x+quad n z x
  let J:=fun x=> (A x:ℂ)+↑(B x)*Complex.I
  let w:ℂ:=↑(1-variance P n z/2:ℝ)+↑(drift P n z)*Complex.I
  obtain ⟨li,mean⟩:=lin_center std hm n z
  obtain ⟨si,qi,vn,vb,qb⟩:=second_terms hm n z
  have ai:Integrable A μ:=(integrable_const _).sub (si.div_const _)
  have bi:Integrable B μ:=li.add qi
  have ji:Integrable J μ:=ai.ofReal.add (bi.ofReal.mul_const _)
  have avg:(∫x,J x ∂μ)=w:=by
    unfold J w
    rw [integral_add ai.ofReal (bi.ofReal.mul_const _),integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]
    unfold A B μ
    rw [integral_sub (integrable_const _) (si.div_const _),integral_div, integral_add li qi, mean,zero_add]
    simp [variance,drift]
  have bm:Measurable B:=(lin_meas n z).add (quad_meas n z)
  have wi:Integrable (fun x=>Complex.exp (↑(B x)*Complex.I)) μ:=
    (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le)
  have h:‖actual P n z-w‖≤40*r^3*size P:=by
    rw [←avg]
    change ‖(∫x,Complex.exp (↑(B x)*Complex.I) ∂μ)-(∫x,J x ∂μ)‖≤_
    rw [←integral_sub wi ji]
    refine (norm_integral_le_of_norm_le ((amp_int hm).const_mul (40*r^3)) ?_).trans_eq
      (integral_const_mul ..)
    filter_upwards with x
    obtain ⟨s,t⟩:=low_slots x z n
    refine (wave_price s t).trans_eq ?_
    unfold r;ring
  have rn:0≤r:=div_nonneg (zero_le_one.trans (freqAmp_ge z)) (sqrt_nonneg _)
  have h':‖w-base P n z‖≤40*(r*size P)^3:=by
    rw [norm_sub_rev]
    exact ref_price (mul_nonneg rn (zero_le_one.trans (size1 hm))) vn vb qb
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ((add_le_add h h').trans ?_)
  change _≤price P*r^3
  have e:=mul_le_mul_of_nonneg_left (le_self_pow₀ (size1 hm) (by decide:3≠0)) (show 0≤40*r^3 by positivity)
  unfold price; linarith

#print axioms local_price
end SelfNormalized.TwoRunBounds.Pop
end
