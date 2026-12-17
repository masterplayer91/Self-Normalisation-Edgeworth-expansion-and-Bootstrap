import SelfNormalized.Section829Box
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
variable {p:ℕ} {l r D a b H δ:ℝ} {d:ℝ→NumSpace p}

/-- Scalar information on the level chart needed for the signed
finite difference. -/
structure WidthPath (d:ℝ→NumSpace p) (l r D:ℝ):Prop where
  range:∀t∈Icc l r,∀i,d t i∈Icc 0 D
  deriv:∀i,∃v:ℝ→ℝ,(∀t∈Icc l r,HasDerivAt (fun s=>d s i) (v t) t) ∧
    (∀t∈Icc l r,|v t|≤D) ∧ (∀t∈Icc l r,∀s∈Icc l r,|v t-v s|≤D*|t-s|)

theorem WidthPath.lip (w:WidthPath d l r D)
    (ha:a∈Icc l r) (hb:b∈Icc l r) (i:degreeSlots p 1):
    |d a i-d b i|≤D*|a-b|:=by
  obtain ⟨v,hv,bv,_⟩:=w.deriv i
  have h:=(convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(hv t ht).hasDerivWithinAt) (C:=D)
    (fun t ht=>by rw [Real.norm_eq_abs];exact bv t ht) hb ha
  simpa only [Real.norm_eq_abs] using h

theorem WidthPath.cancel (w:WidthPath d l r D) (dn:0≤D)
    (ha:a∈Icc l r) (hl:a-H∈Icc l r) (hr:a+δ∈Icc l r)
    (dp:0<δ) (i:degreeSlots p 1):
    |d (a-H) i-d a i+H/δ*(d (a+δ) i-d a i)|≤D*(H^2+δ*|H|):=by
  obtain ⟨v,hv,_,lv⟩:=w.deriv i
  have est(t)(ht:t∈Icc l r):|d t i-d a i-(t-a)*v a|≤D*(t-a)^2:=by
    have sub:=uIcc_subset_Icc ha ht
    have h:=linear_local dn (a:=t) (b:=a) (fun x hx=>hv x (sub hx))
      (fun x hx y hy=>by rw [Real.norm_eq_abs];exact lv x (sub hx) y (sub hy))
    simpa only [smul_eq_mul,Real.norm_eq_abs,sq_abs] using h
  have u:=est _ hl
  have v':=est _ hr
  rw [show a-H-a= -H by ring,neg_sq] at u
  rw [show a+δ-a=δ by ring] at v'
  rw [show d (a-H) i-d a i+H/δ*(d (a+δ) i-d a i)=
       (d (a-H) i-d a i-(-H)*v a)+H/δ*(d (a+δ) i-d a i-δ*v a) by field_simp;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_div,abs_of_pos dp]
  exact (add_le_add u (mul_le_mul_of_nonneg_left v' (by positivity))).trans_eq
    (by field_simp;ring)

theorem WidthPath.compensated (w:WidthPath d l r D) (z:NumSpace p) (dn:0≤D)
    (ha:a∈Icc l r) (hl:a-H∈Icc l r) (hr:a+δ∈Icc l r) (dp:0<δ):
    ‖rectFourier z (d (a-H))-rectFourier z (d a)+
      (↑(H/δ):ℂ)*(rectFourier z (d (a+δ))-rectFourier z (d a))‖≤
    boxPrice p D*boxDecay z*(1+‖z‖)^2*(H^2+δ*|H|):=by
  refine rect_compensated z dn (w.range _ hl) (w.range _ ha) (w.range _ hr)
    dp ?_ ?_ (w.cancel dn ha hl hr dp)
  · intro i
    simpa only [show a-H-a= -H by ring,abs_neg] using w.lip hl ha i
  intro i
  simpa only [show a+δ-a=δ by ring,abs_of_pos dp] using w.lip hr ha i

end SelfNormalized.TwoRunBounds.Pop
end
