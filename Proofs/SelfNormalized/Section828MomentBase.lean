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

theorem double_base_bound (std:standardRows P) (hm:momentBound P 6 M)
    (n:ℕ) (z u:RankPlane p):
    let μ:Measure (Fin p→ℝ):=P
    let F:=∫y,doubleArm n z u y ∂μ
    let F':=∫y,doubleArm n z (flipNum u) y ∂μ
    let G:=∫y,doubleRef n z u y ∂μ
    let L:=mixBudget P*freqAmp z^2*freqAmp u^4
    ‖F-G‖≤L/(√(n:ℝ))^3 ∧ ‖F+F'-2*G‖≤L/(√(n:ℝ))^4:=by
  intro μ
  obtain ⟨fi,gi⟩:=double_int P n z u
  have ti:=(double_int P n z (flipNum u)).1
  have an:0≤freqAmp z^2*freqAmp u^4:=by positivity
  dsimp only
  rw [mul_assoc (mixBudget P)]
  constructor
  · obtain ⟨li,lz⟩:=lin_center std (third_of_six P M hm) n u
    have wi: Integrable (fun y =>(lin n u y:ℂ)*Complex.I) μ:=li.ofReal.mul_const _
    have hi:Integrable (fun y=>doubleArm n z u y-doubleRef n z u y-(lin n u y:ℂ)*Complex.I) μ:=
      (fi.sub gi).sub wi
    have e:=dual_int_bound hm an (by decide:3≤6) hi (fun y=>(dual_base_point n z u y).1)
    have di:Integrable (fun y=>doubleArm n z u y-doubleRef n z u y) μ:=fi.sub gi
    rw [integral_sub di wi] at e
    rw [integral_sub fi gi,integral_mul_const,integral_complex_ofReal,lz,
      Complex.ofReal_zero,zero_mul,sub_zero] at e
    exact e
  have hi:Integrable (fun y=>doubleArm n z u y+doubleArm n z (flipNum u) y-
      2*doubleRef n z u y) μ:=(fi.add ti).sub (gi.const_mul _)
  have e:=dual_int_bound hm an (by decide:4≤6) hi (fun y=>(dual_base_point n z u y).2)
  have ai:Integrable (fun y=>doubleArm n z u y+doubleArm n z (flipNum u) y) μ:=fi.add ti
  rw [integral_sub ai (gi.const_mul _),integral_add fi ti,integral_const_mul] at e
  exact e

end SelfNormalized.TwoRunBounds.Pop
end
