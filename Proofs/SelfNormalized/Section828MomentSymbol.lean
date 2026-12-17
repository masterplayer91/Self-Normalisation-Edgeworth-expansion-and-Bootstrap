import SelfNormalized.Section828MomentPoint
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p j k : ℕ} {M s t v : ℝ} {P : RowLaw p}

variable [NeZero p]

theorem dual_symbol (n:ℕ) (z:RankPlane p) (y:Fin p→ℝ)
    (hj:k=1∧j=4 ∨ k=2∧j=3):
    ‖doubleMark n z k y‖≤2*(freqAmp z*(rowAmp y/√(n:ℝ)))^j:=by
  obtain ⟨s,t⟩:=dual_slots n z y
  rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [doubleMark]
    exact (mix_even_price s (quad n z y)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · simpa [doubleMark] using odd_price s t

theorem dual_mark_point (n:ℕ) (z u:RankPlane p) (y:Fin p→ℝ)
    (hj:k=1∧j=4 ∨ k=2∧j=3):
    let r:=rowAmp y/√(n:ℝ)
    let B:=jetConstant*(freqAmp z^4*freqAmp u^2)
    let h:=doubleMark n z k y
    let f:=doubleArm n z u y
    let f':=doubleArm n z (flipNum u) y
    let g:=doubleRef n z u y
    ‖h*f‖≤B*r^j ∧ ‖h*f'‖≤B*r^j ∧ ‖h*g‖≤B*r^j ∧
    ‖h*f-h*g‖≤B*r^(j+1) ∧ ‖h*f+h*f'-2*(h*g)‖≤B*r^(j+2):=by
  intro r B h f f' g
  have rn:0≤r:=div_nonneg (rowAmp_nn _) (sqrt_nonneg _)
  have a:=freqAmp_ge z
  have b:=freqAmp_ge u
  have ap:0≤freqAmp z:=zero_le_one.trans a
  have j4:j≤4:=by omega
  have sym:‖h‖≤2*(freqAmp z*r)^j:=dual_symbol n z y hj
  have cm (w:ℂ) (hw:‖w‖≤1):‖h*w‖≤B*r^j:=by
    rw [norm_mul]
    have e:=dual_cost rn a b (by norm_num [jetConstant]:(2:ℝ)≤jetConstant)
      (zero_le_one.trans jet_one) j4 (by decide:0≤2)
    rw [pow_zero,mul_one,add_zero] at e
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (sym.trans e)
  refine ⟨cm _ (dual_act n z u y).1,cm _ (dual_act n z (flipNum u) y).1,
    cm _ (dual_act n z u y).2,?_,?_⟩
  · rw [←mul_sub,norm_mul]
    refine (mul_le_mul sym (dual_even n z u y).1 (norm_nonneg _) (by positivity)).trans ?_
    have e:=dual_cost rn a b (by norm_num [jetConstant]:(162:ℝ)≤jetConstant)
      (zero_le_one.trans jet_one) j4 (by decide:1≤2)
    refine le_trans (le_of_eq ?_) e
    unfold r;ring
  · rw [←mul_add,mul_left_comm (2:ℂ) h,←mul_sub,norm_mul]
    refine (mul_le_mul sym (dual_even n z u y).2.2 (norm_nonneg _) (by positivity)).trans ?_
    have e:=dual_cost rn a b (by norm_num [jetConstant]:(400:ℝ)≤jetConstant)
      (zero_le_one.trans jet_one) j4 (by decide:2≤2)
    refine le_trans (le_of_eq ?_) e
    unfold r;ring

end SelfNormalized.TwoRunBounds.Pop
end
