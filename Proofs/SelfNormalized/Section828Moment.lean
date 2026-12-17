import SelfNormalized.Section828MomentBase
import SelfNormalized.Section828MomentSymbol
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

/-- Price each marked double-frequency row, keeping the numerator
reflection. Only six powers of the random amplitude are used. -/
theorem double_mark_bound (hm:momentBound P 6 M)
    (n:ℕ) (z u:RankPlane p) {k j:ℕ} (hj:k=1∧j=4 ∨ k=2∧j=3):
    let μ:Measure (Fin p→ℝ):=P
    let F:=∫y,doubleMark n z k y*doubleArm n z u y ∂μ
    let F':=∫y,doubleMark n z k y*doubleArm n z (flipNum u) y ∂μ
    let G:=∫y,doubleMark n z k y*doubleRef n z u y ∂μ
    let B:=mixBudget P*freqAmp z^4*freqAmp u^2
    ‖F‖≤B/(√(n:ℝ))^j ∧ ‖F'‖≤B/(√(n:ℝ))^j ∧ ‖G‖≤B/(√(n:ℝ))^j ∧
    ‖F-G‖≤B/(√(n:ℝ))^(j+1) ∧ ‖F+F'-2*G‖≤B/(√(n:ℝ))^(j+2):=by
  intro μ
  obtain ⟨fi,gi⟩:=double_mark_int hm n z u k
  have ti:=(double_mark_int hm n z (flipNum u) k).1
  have an:0≤freqAmp z^4*freqAmp u^2:=by positivity
  have pt:=fun y=>dual_mark_point n z u y hj
  have j6:j≤6:=by omega
  dsimp only
  rw [mul_assoc (mixBudget P)]
  refine ⟨dual_int_bound hm an j6 fi (fun y=>(pt y).1),
    dual_int_bound hm an j6 ti (fun y=>(pt y).2.1),
    dual_int_bound hm an j6 gi (fun y=>(pt y).2.2.1),?_,?_⟩
  · rw [←integral_sub fi gi]
    exact dual_int_bound hm an (by omega:j+1≤6) (fi.sub gi) (fun y=>(pt y).2.2.2.1)
  · have ai:Integrable (fun y=>doubleMark n z k y*doubleArm n z u y+
        doubleMark n z k y*doubleArm n z (flipNum u) y) μ:=fi.add ti
    rw [←integral_add fi ti,←integral_const_mul,←integral_sub ai (gi.const_mul _)]
    exact dual_int_bound hm an (by omega:j+2≤6) (ai.sub (gi.const_mul 2)) (fun y=>(pt y).2.2.2.2)

#print axioms double_base_bound
#print axioms double_mark_bound

end SelfNormalized.TwoRunBounds.Pop
end
