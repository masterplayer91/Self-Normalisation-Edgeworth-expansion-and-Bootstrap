import SelfNormalized.Section829BoxSegment
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
variable {D a b c s r H δ : ℝ}

/-- A Taylor estimate at three different widths. The leading scalar
multiple of the derivative cancels up to the supplied width error. -/
theorem seg_comp (s:ℝ) (dp:0<δ) (dif:|a-b|≤D*|H|) (step:|c-b|≤D*δ)
    (cancel:|a-b+H/δ*(c-b)|≤D*(H^2+δ*|H|)):
    ‖segmentProfile s a-segmentProfile s b+
     (↑(H/δ):ℂ)*(segmentProfile s c-segmentProfile s b)‖≤
    2*(D+|s| * D^2)*(H^2+δ*|H|):=by
  let V:=segSlope s b
  let R:=fun x=>segmentProfile s x-segmentProfile s b-(↑(x-b):ℂ)*V
  have e:segmentProfile s a-segmentProfile s b+
       (↑(H/δ):ℂ)*(segmentProfile s c-segmentProfile s b)=
       R a+(↑(H/δ):ℂ)*R c+V*↑(a-b+H/δ*(c-b)):=by
    unfold R
    push_cast;ring
  have h:‖R a‖≤2*|s| * (D*|H|)^2:=
    (seg_linear s a b).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) dif _) (by positivity))
  have k:‖R c‖≤2*|s| * (D*δ)^2:=
    (seg_linear s c b).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) step _) (by positivity))
  rw [e]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos dp]
  refine (add_le_add (add_le_add h (mul_le_mul_of_nonneg_left k (by positivity)))
    (mul_le_mul (seg_slope s b) cancel (abs_nonneg _) (by norm_num))).trans_eq ?_
  rw [mul_pow D |H|,sq_abs]
  field_simp
  ring

def segmentCost (D:ℝ):ℝ:=4*(1+D)^2

theorem segmentCost_pos (dn:0≤D):0<segmentCost D:=by unfold segmentCost;positivity

theorem seg_price1 (dn:0≤D) (s q:ℝ) (big:1+|s|≤q):
    2*D≤segmentCost D*(1/(1+|s|))*q:=by
  have sk:=segmentCost_pos dn
  calc
    _ ≤segmentCost D:=by unfold segmentCost;nlinarith
    _ =segmentCost D*(1/(1+|s|))*(1+|s|):=by field_simp
    _ ≤_:=mul_le_mul_of_nonneg_left big (by positivity)

theorem seg_price2 (dn:0≤D) (s q:ℝ) (big:1+|s|≤q):
    2*(D+|s| * D^2)≤segmentCost D*(1/(1+|s|))*q^2:=by
  have sk:=segmentCost_pos dn
  calc
    _ ≤segmentCost D*(1+|s|):=by
      unfold segmentCost
      linarith only [dn,sq_nonneg D,abs_nonneg s,mul_nonneg (abs_nonneg s) dn,
        mul_nonneg (abs_nonneg s) (sq_nonneg D)]
    _ =segmentCost D*(1/(1+|s|))*(1+|s|)^2:=by field_simp;ring
    _ ≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) big _) (by positivity)

end SelfNormalized.TwoRunBounds.Pop
end
