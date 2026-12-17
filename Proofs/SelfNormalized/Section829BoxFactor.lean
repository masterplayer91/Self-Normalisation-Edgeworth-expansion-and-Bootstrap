import SelfNormalized.Section829BoxProduct
import SelfNormalized.Section829BoxCost
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
variable {D a b c s r H δ : ℝ}

theorem seg_pair (s q:ℝ) (big:1+|s|≤q) (dn:0≤D)
    (ha:a∈Icc 0 D) (hb:b∈Icc 0 D) (rn:0≤r) (dif:|a-b|≤D*r):
    BoxPair (segmentCost D*(1/(1+|s|))) q r (segmentProfile s a) (segmentProfile s b):=by
  have sk:=segmentCost_pos dn
  have h:2*(2+D)≤segmentCost D:=by unfold segmentCost;nlinarith
  have k:=mul_le_mul_of_nonneg_right h (show 0≤1/(1+|s|) by positivity)
  refine ⟨by positivity,(seg_value s ha).trans k,(seg_value s hb).trans k,?_⟩
  refine (seg_diff s a b).trans ((mul_le_mul_of_nonneg_left dif (by norm_num:0≤(2:ℝ))).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (seg_price1 dn s q big) rn

theorem seg_triple (s q:ℝ) (big:1+|s|≤q) (dn:0≤D)
    (ha:a∈Icc 0 D) (hb:b∈Icc 0 D) (hc:c∈Icc 0 D)
    (dp:0<δ) (dif:|a-b|≤D*|H|) (step:|c-b|≤D*δ)
    (cancel:|a-b+H/δ*(c-b)|≤D*(H^2+δ*|H|)):
    BoxTriple (segmentCost D*(1/(1+|s|))) q H δ
      (segmentProfile s a) (segmentProfile s b) (segmentProfile s c):=by
  exact ⟨seg_pair _ _ big dn ha hb (abs_nonneg _) dif,seg_pair _ _ big dn hc hb dp.le step,
    (seg_comp s dp dif step cancel).trans (mul_le_mul_of_nonneg_right
      (seg_price2 dn s q big) (by positivity))⟩

def boxDecay {p:ℕ} (z:NumSpace p):ℝ:=∏i,1/(1+|z i|)
def boxPrice (p:ℕ) (D:ℝ):ℝ:=(4*segmentCost D)^(Fintype.card (degreeSlots p 1))

theorem boxPrice_pos (p:ℕ) (dn:0≤D):0<boxPrice p D:=by
  have sk:=segmentCost_pos dn
  unfold boxPrice
  positivity

theorem boxDecay_pos {p:ℕ} (z:NumSpace p):0<boxDecay z:=by
  unfold boxDecay
  exact Finset.prod_pos fun _ _=>by positivity

theorem box_price {p:ℕ} (z:NumSpace p) (D:ℝ):
    (∏i,4*(segmentCost D*(1/(1+|z i|))))=boxPrice p D*boxDecay z:=by
  simp only [←mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,boxPrice,boxDecay,mul_pow]

end SelfNormalized.TwoRunBounds.Pop
end
