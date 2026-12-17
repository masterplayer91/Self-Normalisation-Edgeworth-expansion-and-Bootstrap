import SelfNormalized.Section829BoxFactor
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
variable {p:ℕ} {D r H δ:ℝ} {a b c:NumSpace p}

theorem rect_factor (z:NumSpace p) (ha:∀i,a i∈Icc 0 D):
    rectFourier z a=∏i,segmentProfile (z i) (a i):=
  moving_integral_factor z a fun i=>(ha i).1

theorem rect_pair (z:NumSpace p) (hd:0≤D)
    (ha:∀i,a i∈Icc 0 D) (hb:∀i,b i∈Icc 0 D)
    (hr:0≤r) (diff:∀i,|a i-b i|≤D*r):
    BoxPair (boxPrice p D*boxDecay z) (1+‖z‖) r (rectFourier z a) (rectFourier z b):=by
  rw [rect_factor z ha,rect_factor z hb,←box_price]
  refine BoxPair.prod (by positivity) hr ?_ _
  intro i
  have h:|z i|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
  exact seg_pair _ _ (add_le_add le_rfl h) hd (ha i) (hb i) hr (diff i)

theorem rect_value (z:NumSpace p) (hd:0≤D) (ha:∀i,a i∈Icc 0 D):
    ‖rectFourier z a‖≤boxPrice p D*boxDecay z:=
  (rect_pair z hd ha ha (le_refl 0) (by simp)).left

theorem rect_diff (z:NumSpace p) (hd:0≤D)
    (ha:∀i,a i∈Icc 0 D) (hb:∀i,b i∈Icc 0 D)
    (hr:0≤r) (diff:∀i,|a i-b i|≤D*r):
    ‖rectFourier z a-rectFourier z b‖≤boxPrice p D*boxDecay z*(1+‖z‖)*r:=
  (rect_pair z hd ha hb hr diff).diff

/-- Compensation of the displaced box by a forward difference. Each
coordinate retains its reciprocal frequency factor. -/
theorem rect_compensated (z:NumSpace p) (hd:0≤D)
    (ha:∀i,a i∈Icc 0 D) (hb:∀i,b i∈Icc 0 D) (hc:∀i,c i∈Icc 0 D)
    (dn:0<δ) (diff:∀i,|a i-b i|≤D*|H|) (step:∀i,|c i-b i|≤D*δ)
    (cancel:∀i,|a i-b i+H/δ*(c i-b i)|≤D*(H^2+δ*|H|)):
    ‖rectFourier z a-rectFourier z b+
      (↑(H/δ):ℂ)*(rectFourier z c-rectFourier z b)‖≤
    boxPrice p D*boxDecay z*(1+‖z‖)^2*(H^2+δ*|H|):=by
  rw [rect_factor z ha,rect_factor z hb,rect_factor z hc,←box_price]
  refine (BoxTriple.prod (by positivity) dn ?_ Finset.univ).rem
  intro i
  have h:|z i|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
  exact seg_triple _ _ (add_le_add le_rfl h) hd (ha i) (hb i) (hc i) dn (diff i) (step i) (cancel i)

#print axioms rect_value
#print axioms rect_diff
#print axioms rect_compensated

end SelfNormalized.TwoRunBounds.Pop
end
