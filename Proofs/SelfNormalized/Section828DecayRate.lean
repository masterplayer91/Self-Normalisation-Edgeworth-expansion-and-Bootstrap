import SelfNormalized.Section828Base
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}



theorem doubleRate_pos (bp:0<b) (ru:ρ<1):0<doubleRate b ρ:=
  half_pos (mixRate_pos bp ru)

theorem deficit_exp (bp:0<b) (ru:ρ<1) (sn:0≤s) (su:s≤1):
    (1+exp (-damping b ρ*s))/2 ≤ exp (-mixRate b ρ*s):=by
  let d:=damping b ρ
  have dp:0<d:=damping_pos bp ru
  have pmt:=exp_payment _ (mul_nonneg dp.le sn)
  have e:0≤1-exp (-(d*s)):=sub_nonneg.mpr (exp_le_one_iff.mpr (by simp [mul_nonneg dp.le sn]))
  have low:=mul_le_of_le_one_right dp.le su
  have k:d*s≤(1-exp (-(d*s)))*(1+d):=
    pmt.trans (mul_le_mul_of_nonneg_left (by linarith only [low]) e)
  refine le_trans ?_ (Real.add_one_le_exp _)
  change (1+exp (-d*s))/2≤ -(d/(4*(1+d)))*s+1
  rw [neg_mul,neg_mul,div_mul_eq_mul_div,neg_add_eq_sub,le_sub_comm]
  rw [div_le_iff₀ (by positivity)]
  linarith only [k,mul_nonneg dp.le sn]

theorem combine_exp {v:ℝ} (bp:0<b) (ru:ρ<1)
    (hs:v≤exp (-mixRate b ρ*s)) (ht:v≤exp (-mixRate b ρ*t)):
    v≤exp (-doubleRate b ρ*(s+t)):=by
  have m:=mixRate_pos bp ru
  unfold doubleRate
  rcases le_total s t with h|h
  · exact ht.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h m.le]))
  exact hs.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h m.le]))

#print axioms deficit_exp
#print axioms combine_exp
end SelfNormalized.TwoRunBounds.Pop
end
