import SelfNormalized.Section821OneDecision
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}


/-- A comparison of projected affine ranks is equivalent to four
unprojected inequalities. The two range conditions are necessary at
the endpoints of the projection interval. -/
theorem raw_order {v y d:ℝ} (dp:0≤d):
    max 0 (min 1 v)+d<max 0 (min 1 y) ↔
    d<y ∧ d<1 ∧ v+d<1 ∧ v+d<y:=by
  constructor
  · intro h
    have m:0≤max 0 (min 1 v):=le_max_left ..
    have z:max 0 (min 1 v)+d<min 1 y:=
      (lt_max_iff.mp h).resolve_left (not_lt.mpr (add_nonneg m dp))
    have t:=lt_min_iff.mp z
    have e:min 1 v≤max 0 (min 1 v):=le_max_right ..
    have j:v≤max 0 (min 1 v):=by
      have hv:v≤1:=by
        by_contra! bad
        rw [min_eq_left bad.le] at e t
        linarith only [t.1,e,dp]
      exact (min_eq_right hv).ge.trans e
    exact ⟨by linarith only [m,t.2],by linarith only [m,t.1],by linarith only [j,t.1],by linarith only [j,t.2]⟩
  · rintro ⟨a,b,c,e⟩
    refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right ..)
    · rw [←lt_sub_iff_add_lt]
      exact max_lt (sub_pos.mpr b) ((min_le_right ..).trans_lt (lt_sub_iff_add_lt.mpr c))
    · rw [←lt_sub_iff_add_lt]
      exact max_lt (sub_pos.mpr a) ((min_le_right ..).trans_lt (lt_sub_iff_add_lt.mpr e))

theorem rank_order {x w d v y b:ℝ} (dp:0≤d):
    above s b w (max 0 (min 1 v))+d<below s b x (max 0 (min 1 y)) ↔
    s≤x ∧ w≤b ∧ d<y ∧ d<1 ∧ v+d<1 ∧ v+d<y:=by
  by_cases hx:x<s
  · rw [below,if_pos hx]
    have h:0≤above s b w (max 0 (min 1 v)):=by
      unfold above;split
      · exact zero_le_one
      · exact le_max_left ..
    exact iff_of_false (not_lt.mpr (add_nonneg h dp)) (fun q=>not_le.mpr hx q.1)
  by_cases hw:b<w
  · rw [above,if_pos hw,below,if_neg hx]
    have h:max 0 (min 1 y)≤1:=max_le zero_le_one (min_le_left ..)
    exact iff_of_false (not_lt.mpr (h.trans (le_add_of_nonneg_right dp))) (fun q=>not_le.mpr hw q.2.1)
  simp only [above,below,if_neg hx,if_neg hw,le_of_not_gt hx,le_of_not_gt hw,true_and,raw_order dp]

end OrdinaryWildThreeHalves.EvenFit.One
