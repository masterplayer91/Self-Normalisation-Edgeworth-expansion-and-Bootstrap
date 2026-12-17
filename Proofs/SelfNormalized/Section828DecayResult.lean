import SelfNormalized.Section828DecayRate
import SelfNormalized.Section828DecayEnvelope
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

/-- Attenuating the numerator at z leaves all of its scatter in the
oscillatory phase, which therefore has frequency (u.1,z.2+u.2). -/
theorem doubleArm_weight (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ):
    doubleArm n z u y=(light n z y:ℂ)*rowWave n (u.1,z.2+u.2) y:=by
  have e:quad n (u.1,z.2+u.2) y=quad n z y+quad n u y:=by
    simp only [quad,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]
  have h:lin n (u.1,z.2+u.2) y=lin n u y:=rfl
  unfold doubleArm mixArm rowWave rowNormal light
  rw [e,h,mul_assoc,←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  ring_nf

variable [NeZero p]

theorem doubleArm_osc (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z u:RankPlane p):
    ‖∫y,doubleArm n z u y ∂(P:Measure (Fin p→ℝ))‖ ≤
      exp (-mixRate b ρ*min 1 (firstEnergy u/n)):=by
  let v:RankPlane p:=(u.1,z.2+u.2)
  have vm:Measurable (rowWave n v):=by
    have l:=lin_meas n v
    have q:=quad_meas n v
    unfold rowWave;fun_prop
  have v1(y):‖rowWave n v y‖≤1:=(Complex.norm_exp_ofReal_mul_I _).le
  have e:=weighted_deficit (light_int P n z) (light_pos n z) (light_le n z) vm v1
  simp_rw [doubleArm_weight]
  refine e.trans (le_trans ?_ (deficit_exp bp ru
    (show 0≤min 1 (firstEnergy u/n) by unfold firstEnergy;positivity) (min_le_left ..)))
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (actual_damping gap bp ru n v)) (by norm_num)

theorem doubleArm_damp (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z u:RankPlane p):
    ‖∫y,doubleArm n z u y ∂(P:Measure (Fin p→ℝ))‖ ≤
      exp (-doubleRate b ρ*(min 1 (firstEnergy z/n)+min 1 (firstEnergy u/n))):=by
  refine combine_exp bp ru (light_bound gap bp ru n z ?_) (doubleArm_osc gap bp ru n z u)
  intro y
  rw [doubleArm,norm_mul,rowWave,Complex.norm_exp_ofReal_mul_I,mul_one,mixArm_norm]
  exact le_rfl

theorem doubleRef_damp (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z u:RankPlane p):
    ‖∫y,doubleRef n z u y ∂(P:Measure (Fin p→ℝ))‖ ≤
      exp (-doubleRate b ρ*(min 1 (firstEnergy z/n)+min 1 (firstEnergy u/n))):=by
  refine combine_exp bp ru (light_bound gap bp ru n z ?_) (light_bound gap bp ru n u ?_)
  · intro y
    rw [doubleRef,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mixArm_le ..)).trans_eq (mixArm_norm ..)
  intro y
  rw [doubleRef,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mixArm_le ..)).trans_eq (mixArm_norm ..)

#print axioms doubleRate_pos
#print axioms doubleArm_damp
#print axioms doubleRef_damp
end SelfNormalized.TwoRunBounds.Pop
end
