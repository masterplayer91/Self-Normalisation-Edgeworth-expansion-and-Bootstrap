import SelfNormalized.Section818ScatterPen
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

/-- Price of the exact one-column nonlinear tangent error under bounded
wild multipliers. Both numerator and scatter use the same draws. -/
theorem price (wt:weightClass ν B) (gap:ScalarGap ν c) (cp:0<c) (d:Vec n)
    (an:0≤A) (dn:1≤D) (ln:0≤L) (bn:0≤B) (tn:0≤t) (tu:t≤L*√D) (g:Design D A d):
    (sample ν n).real (failure d t) ≤
      pen A B L c * (exp (-t^2/2)*(1+t)*bill D d) :=by
  have dp:=zero_lt_one.trans_le dn
  have h0:=shellK_nonneg
  have f:=stripSize_pos (slope_positive cp (realBound A B (scale L)))
  have bf:=bill_nn dp.le d
  have base:0≤exp (-t^2/2)*(1+t)*bill D d:=by positivity
  rcases le_total (∑i,d i^2) (1/2:ℝ) with lo|hi
  · exact (measureReal_le_one.trans (low_design dn tn tu g lo)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) base)
  let σ:=√(bill D d)
  have sp:0<σ:=sqrt_pos.mpr (bill_positive dn hi)
  have eq:σ^2=bill D d:=sq_sqrt bf
  have four:(∑i,d i^4)≤σ^2:=by
    rw [eq,bill]
    exact (le_mul_of_one_le_left (by positivity) dn).trans (le_add_of_nonneg_left (sq_nonneg _))
  have lp:0≤scale L:=by unfold scale;positivity
  let r:=t^2+1/σ
  let F:=stripSize (slope c (realBound A B (scale L)))
  have price' : (sample ν n).real (failure d t) ≤
      shellK*exp (-t^2/2+cost A B (scale L))*F*(1+t)*σ^2:=by
    refine nonlinear_shell (X:=U d) (Y:=V d) (sample ν n) (by unfold U;fun_prop)
      (by unfold V;fun_prop) tn sp (le_refl r) ?_
    intro s hs h
    have cap:=shift_cap dn ln tn tu sp hs
    exact ⟨scatter_int wt d t s, scatter_mgf wt an bn lp dn sp d g.sq g.center g.cube g.cap
      eq.ge cap.1 cap.2,scatter_strip wt gap cp d dn lp bn sp cap.1 cap.2 g.cap hi four⟩
  refine price'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity:0≤4*exp (L^2*A))) base))
  unfold F
  rw [eq,exp_add]
  exact le_of_eq (by ring)

theorem both_signs (wt:weightClass ν B) (gap:ScalarGap ν c) (cp:0<c) (d:Vec n)
    (an:0≤A) (dn:1≤D) (ln:0≤L) (bn:0≤B) (tn:0≤t) (tu:t≤L*√D) (g:Design D A d):
    (sample ν n).real (failure d t) + (sample ν n).real (failure (-d) t) ≤
      (2*pen A B L c) * (exp (-t^2/2)*(1+t)*bill D d) :=by
  refine (add_le_add (price wt gap cp d an dn ln bn tn tu g)
    (price wt gap cp (-d) an dn ln bn tn tu g.neg)).trans_eq ?_
  rw [neg_bill];ring

end Scatter

end OrdinaryWildThreeHalves.EvenFit
