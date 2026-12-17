import SelfNormalized.Section827PopMove
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {η V C:ℝ}
    {x:Rows n p} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

def evenValue (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (x:Rows n p) (t:ℝ):ℝ:=
    (∫z,translate (center x) (jetBand w χ x (t,0)) z*
      ((approx P n z+approx P n (flipNum z))/2)).re

theorem even_eq (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (vp:0<V) (lip:JetLip w χ η (damping b ρ) V x) (ep:0<η)
    (sym:∀s,w (-s)=w s) (ht:t∈Icc η (1-η)):
    value P w χ x (t,0)=evenValue P w χ x t:=by
  have h:=(mass_integral std hm gap bp ru vp.le (lip.1 _ (jet_in_area ep ht)) (center x)).1
  have e (z:RankPlane p):
      translate (center x) (jetBand w χ x (t,0)) (flipNum z)=
      translate (center x) (jetBand w χ x (t,0)) z:=by
    have eq:planePair (flipNum z) (center x)=planePair z (center x):=by
      simp [planePair,flipNum,center]
    unfold translate jetBand
    rw [eq,scatterWeight_even (boxProfile_even sym _ _) 4 n]
  exact congrArg Complex.re (mul_even (f:=approx P n) e h).2

theorem centered (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (vp:0<V) (lip:JetLip w χ η (damping b ρ) V x) (ep:0<η)
    (sym:∀s,w (-s)=w s) (le:1/(n:ℝ)^2≤η/(16*p)) (enc:Enclosure P w χ x η C)
    (ht:t∈Icc η (1-η)):
    |cdf P n t-evenValue P w χ x t|≤(C+slope P (damping b ρ) V)/(n:ℝ)^2:=by
  let d:=1/(n:ℝ)^2
  have dn:0≤d:=by unfold d;positivity
  have eq:lowerPrediction P w χ x t=value P w χ x (t,-d):=by
    unfold lowerPrediction prediction lower value jetBand inset
    simp only [sub_eq_add_neg,d]
  have eq':upperPrediction P w χ x t=value P w χ x (t,d):=rfl
  have l:=value_shift std hm gap bp ru vp lip ep le ht (s:=-d) (by rw [abs_neg,abs_of_nonneg dn])
  have u:=value_shift std hm gap bp ru vp lip ep le ht (s:=d) (by rw [abs_of_nonneg dn])
  have c:=enc t ht
  rw [eq,eq'] at c
  rw [←even_eq std hm gap bp ru vp lip ep sym ht,add_div,abs_le]
  exact ⟨by linarith only [c.1,(abs_le.mp l).1],by linarith only [c.2,(abs_le.mp u).2]⟩

#print axioms centered
end SelfNormalized.TwoRunBounds.Pop
end
