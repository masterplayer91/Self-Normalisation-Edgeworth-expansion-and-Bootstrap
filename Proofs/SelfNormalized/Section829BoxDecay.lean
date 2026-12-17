import SelfNormalized.Section829BoxChart
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

theorem boxDecay_le_one (z:NumSpace p):boxDecay z≤1:=by
  exact Finset.prod_le_one (fun _ _=>by positivity)
    (fun i _=>one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (le_add_of_nonneg_right (abs_nonneg (z i))) |>.trans (by norm_num))

theorem boxDecay_linear (z:NumSpace p):boxDecay z*(1+‖z‖)≤1:=by
  classical
  have pos:=boxDecay_pos z
  have le:1≤1/boxDecay z:=(one_le_div pos).mpr (boxDecay_le_one z)
  rw [mul_comm,←le_div_iff₀ pos,add_comm,←le_sub_iff_add_le]
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr le)).mpr
  intro i
  have b:boxDecay z≤1/(1+|z i|):=by
    unfold boxDecay
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    refine mul_le_of_le_one_left (by positivity) (Finset.prod_le_one (fun _ _=>by positivity) ?_)
    intro j _
    exact (div_le_one (by positivity:0<1+|z j|)).mpr (le_add_of_nonneg_right (abs_nonneg _))
  rw [Real.norm_eq_abs,le_sub_iff_add_le,add_comm,le_div_iff₀ pos,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp b

theorem rect_uniform {D:ℝ} {a:NumSpace p} (z:NumSpace p) (dn:0≤D)
    (ha:∀i,a i∈Icc 0 D):‖rectFourier z a‖≤boxPrice p D:=
  (rect_value z dn ha).trans
    (mul_le_of_le_one_right (boxPrice_pos p dn).le (boxDecay_le_one z))

theorem rect_uniform_diff {D r:ℝ} {a b:NumSpace p} (z:NumSpace p) (dn:0≤D)
    (ha:∀i,a i∈Icc 0 D) (hb:∀i,b i∈Icc 0 D) (rn:0≤r)
    (dif:∀i,|a i-b i|≤D*r):‖rectFourier z a-rectFourier z b‖≤boxPrice p D*r:=by
  refine (rect_diff z dn ha hb rn dif).trans (mul_le_mul_of_nonneg_right ?_ rn)
  rw [mul_assoc]
  exact mul_le_of_le_one_right (boxPrice_pos p dn).le (boxDecay_linear z)

end SelfNormalized.TwoRunBounds.Pop
end
