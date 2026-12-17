import SelfNormalized.Section826TailMatrix
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem trial_squeeze {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {E S:Set X} (em:MeasurableSet E) {lo hi:X→ℝ} (li:Integrable lo Q) (ui:Integrable hi Q)
    {e l h δ:ℝ} (ll:|(∫w,lo w ∂Q)-l|≤e) (uu:|(∫w,hi w ∂Q)-h|≤e)
    (test:∀w,lo w≤E.indicator (fun _=>(1:ℝ)) w+δ+S.indicator (fun _=>1) w ∧
      E.indicator (fun _=>(1:ℝ)) w≤hi w+δ+S.indicator (fun _=>1) w):
    l-(δ+e+Q.real S) ≤ Q.real E ∧ Q.real E ≤ h+(δ+e+Q.real S):=by
  have il:|(∫w,lo w-δ ∂Q)-(l-δ)|≤e:=by
    rw [integral_sub li (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
      sub_sub_sub_cancel_right]
    exact ll
  have iu:|(∫w,hi w+δ ∂Q)-(h+δ)|≤e:=by
    rw [integral_add ui (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
      add_sub_add_right_eq_sub]
    exact uu
  have q:=trial_bracket (S:=S) em (li.sub (integrable_const δ)) (ui.add (integrable_const δ))
    zero_le_one il iu (fun w=>⟨by change lo w-δ≤_;linarith [(test w).1],(test w).2⟩)
    (v:=(l+h)/2) (d:=(h-l)/2+δ) (by linarith) (by linarith)
  rw [abs_le,one_mul] at q
  constructor <;>linarith

#print axioms trial_squeeze
end SelfNormalized.TwoRunBounds.Pop
end
