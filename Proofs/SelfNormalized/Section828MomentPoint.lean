import SelfNormalized.Section828MomentScalar
import SelfNormalized.Section828MomentInt
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p j k : ℕ} {M s t v : ℝ} {P : RowLaw p}

theorem dual_cost {r A B C h:ℝ} {a b:ℕ}
    (rn:0≤r) (ao:1≤A) (bo:1≤B) (hl:h≤C) (cn:0≤C)
    (ja:j≤a) (kb:k≤b):
    h*(A*r)^j*(B*r)^k≤C*(A^a*B^b)*r^(j+k):=by
  have ap:0≤A:=zero_le_one.trans ao
  have bp:0≤B:=zero_le_one.trans bo
  rw [show h*(A*r)^j*(B*r)^k=h*(A^j*B^k)*r^(j+k) by rw [pow_add,mul_pow,mul_pow];ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hl (mul_le_mul
    (pow_le_pow_right₀ ao ja) (pow_le_pow_right₀ bo kb) (by positivity) (by positivity))
    (by positivity) cn) (by positivity)

variable [NeZero p]
theorem dual_slots (n:ℕ) (z:RankPlane p) (y:Fin p→ℝ):
    let d:=freqAmp z*(rowAmp y/√(n:ℝ))
    |lin n z y|≤d ∧ |quad n z y|≤d^2:=by
  dsimp only
  rw [←mul_div_assoc]
  exact low_slots y z n

theorem dual_even (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ):
    let d:=freqAmp u*(rowAmp y/√(n:ℝ))
    ‖doubleArm n z u y-doubleRef n z u y‖≤81*d ∧
    ‖doubleArm n z u y+doubleArm n z (flipNum u) y-2*doubleRef n z u y‖≤200*d^4 ∧
    ‖doubleArm n z u y+doubleArm n z (flipNum u) y-2*doubleRef n z u y‖≤200*d^2:=by
  intro d
  let a:=mixArm (lin n z y) (quad n z y)
  have drop (b:ℂ):‖a*b‖≤‖b‖:=by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (mixArm_le ..)
  obtain ⟨s,t⟩:=dual_slots n u y
  obtain ⟨o,e,g⟩:=wave_pair_cost s t
  unfold doubleArm doubleRef rowWave
  rw [lin_flip,show quad n (flipNum u) y=quad n u y from rfl,
    ←mul_sub,←mul_add,mul_left_comm (2:ℂ) (mixArm _ _),←mul_sub]
  exact ⟨(drop _).trans o,(drop _).trans e,(drop _).trans g⟩

theorem dual_act (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ):
    ‖doubleArm n z u y‖≤1 ∧ ‖doubleRef n z u y‖≤1:=by
  rw [doubleArm,doubleRef,norm_mul,norm_mul,rowWave,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact ⟨mixArm_le ..,(mul_le_of_le_one_right (norm_nonneg _) (mixArm_le ..)).trans (mixArm_le ..)⟩

theorem dual_base_point (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ):
    let r:=rowAmp y/√(n:ℝ)
    let L:=jetConstant*(freqAmp z^2*freqAmp u^4)
    ‖doubleArm n z u y-doubleRef n z u y-(lin n u y:ℂ)*Complex.I‖≤L*r^3 ∧
    ‖doubleArm n z u y+doubleArm n z (flipNum u) y-2*doubleRef n z u y‖≤L*r^4:=by
  intro r L
  have rn:0≤r:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  have a:=freqAmp_ge z
  have b:=freqAmp_ge u
  obtain ⟨s,t⟩:=dual_slots n z y
  obtain ⟨h,g⟩:=dual_slots n u y
  constructor
  · refine (cross_drift s t h g).trans ?_
    have x:=dual_cost rn a b (by norm_num:(80:ℝ)≤100) (by norm_num)
      (by decide:0≤2) (by decide:3≤4)
    have w:=dual_cost rn a b (by norm_num:(16:ℝ)≤100) (by norm_num)
      (by decide:2≤2) (by decide:1≤4)
    rw [pow_zero,mul_one] at x
    rw [pow_one] at w
    refine (add_le_add x w).trans ?_
    have n:0≤freqAmp z^2*freqAmp u^4*r^3:=by positivity
    unfold L
    norm_num [jetConstant] at *
    linarith only [n]
  · have x:=dual_cost rn a b (by norm_num [jetConstant]:(200:ℝ)≤jetConstant)
      (zero_le_one.trans jet_one) (by decide:0≤2) (by decide:4≤4)
    rw [pow_zero,mul_one] at x
    exact (dual_even n z u y).2.1.trans x

end SelfNormalized.TwoRunBounds.Pop
end
