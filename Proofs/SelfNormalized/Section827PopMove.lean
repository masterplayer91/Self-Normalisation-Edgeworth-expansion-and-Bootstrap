import SelfNormalized.Section827PopLip
import SelfNormalized.Section827TaylorMotion
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {η V:ℝ}
    {x:Rows n p} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

def value (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (x:Rows n p) (u:ℝ×ℝ):ℝ:=
    (∫z,translate (center x) (jetBand w χ x u) z*approx P n z).re

def slope (P:RowLaw p) (a V:ℝ):ℝ:=
  massCost P a * (V*(expCost a (4*firstOrder p (scatterOrder p+1))+1))

theorem slope_pos (P:RowLaw p) (ap:0<a) (vp:0<V):0<slope P a V:=by
  have e:=expCost_pos ap (4*firstOrder p (scatterOrder p+1))
  have f:=mass_pos P a
  unfold slope;positivity

theorem value_move (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (vp:0<V) (lip:JetLip w χ η (damping b ρ) V x)
    {u v:ℝ×ℝ} (hu:u∈jetArea p η) (hv:v∈jetArea p η):
    |value P w χ x u-value P w χ x v|≤slope P (damping b ρ) V*‖u-v‖:=by
  have i:=fun u hu=>(mass_integral std hm gap bp ru vp.le (lip.1 u hu) (center x)).1
  have h:=(mass_integral std hm gap bp ru (by positivity) (lip.2 u hu v hv) (center x)).2
  unfold value
  rw [←Complex.sub_re,←integral_sub (i u hu) (i v hv)]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [translate,sub_mul] at h ⊢
  exact h.trans_eq (by unfold slope;ring)

theorem value_shift (std:standardRows P) (hm:momentBound P 3 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (vp:0<V) (lip:JetLip w χ η (damping b ρ) V x) (ep:0<η)
    (le:1/(n:ℝ)^2≤η/(16*p)) (ht:t∈Icc η (1-η)) (hd:|s|≤1/(n:ℝ)^2):
    |value P w χ x (t,s)-value P w χ x (t,0)|≤slope P (damping b ρ) V/(n:ℝ)^2:=by
  have hv:(t,s)∈jetArea p η:=⟨ht,abs_le.mp (hd.trans le)⟩
  have mov:=value_move std hm gap bp ru vp lip hv (jet_in_area ep ht)
  have e:‖(t,s)-(t,(0:ℝ))‖=|s|:=by simp [Prod.norm_def]
  rw [e] at mov
  rw [←mul_one_div]
  exact mov.trans (mul_le_mul_of_nonneg_left hd (slope_pos P (damping_pos bp ru) vp).le)

#print axioms value_move
#print axioms value_shift
end SelfNormalized.TwoRunBounds.Pop
end
