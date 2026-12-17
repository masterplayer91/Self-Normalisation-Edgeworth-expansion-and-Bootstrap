import SelfNormalized.Section828RefBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1000000
variable {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
  {f g h:X→ℝ} {S:Set X} {A B J L N s t:ℝ} {n:ℕ} [NeZero n]

/-- On the regular designs use the individual reference errors together
with the first absolute moment of the mark. On the exceptional set use
the full-sample Lipschitz estimate for the reference instead. -/
theorem ref_mean_abs (bn:0≤B) (jn:0≤J) (nn:0≤N) (fi:Integrable f Q)
    (fb:∀x,|f x|≤B) (fm:(∫x,|f x| ∂Q)≤A/n) (rare:Q.real S≤L/(n:ℝ)^2)
    (gs:∀x∉S,|g x-s|≤N/(n:ℝ)^2) (ht:∀x∉S,|h x-t|≤N/(n:ℝ)^2)
    (lip:∀x,|g x-h x|≤J*|s-t|) (st:|s-t|≤1/(n:ℝ)) :
    (∫x,|f x*((g x-h x)-(s-t))| ∂Q) ≤ (2*N*A+B*(J+1)*L)/(n:ℝ)^3:=by
  let R:=toMeasurable Q S
  have mr:MeasurableSet R:=measurableSet_toMeasurable _ _
  have rr:Q.real R≤L/(n:ℝ)^2:=by
    unfold R Measure.real
    rw [measure_toMeasurable]
    exact rare
  let d:=2*N/(n:ℝ)^2
  let e:=B*(J+1)/n
  have dn:0≤d:=by unfold d;positivity
  have en:0≤e:=by unfold e;positivity
  have i:Integrable (fun x=>d*|f x|) Q:=fi.abs.const_mul d
  have j:Integrable (R.indicator (fun _=>e)) Q:=(integrable_const e).indicator mr
  have bd(x:X): |f x*((g x-h x)-(s-t))| ≤ d*|f x|+R.indicator (fun _=>e) x:=by
    rw [abs_mul]
    by_cases r:x∈R
    · rw [indicator_of_mem r]
      have u:|(g x-h x)-(s-t)|≤(J+1)/n:=by
        refine (abs_sub ..).trans ((add_le_add (lip x) le_rfl).trans ?_)
        rw [←add_one_mul,←mul_one_div]
        exact mul_le_mul_of_nonneg_left st (by positivity)
      apply le_add_of_nonneg_of_le (mul_nonneg dn (abs_nonneg _))
      exact (mul_le_mul (fb x) u (abs_nonneg _) bn).trans_eq (mul_div_assoc ..).symm
    have z:x∉S:=fun hx=>r (subset_toMeasurable Q S hx)
    rw [indicator_of_not_mem r,add_zero,mul_comm d]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show g x-h x-(s-t)=(g x-s)-(h x-t) by ring]
    exact (abs_sub ..).trans ((add_le_add (gs x z) (ht x z)).trans_eq (by unfold d;ring))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _=>abs_nonneg _) (i.add j)
    (ae_of_all _ bd)).trans ?_
  rw [integral_add' i j,integral_const_mul,integral_indicator_const e mr,smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left fm dn) (mul_le_mul_of_nonneg_right rr en)).trans_eq ?_
  unfold d e
  ring

theorem ref_mean (bn:0≤B) (jn:0≤J) (nn:0≤N) (fi:Integrable f Q)
    (fb:∀x,|f x|≤B) (fm:(∫x,|f x| ∂Q)≤A/n) (rare:Q.real S≤L/(n:ℝ)^2)
    (gs:∀x∉S,|g x-s|≤N/(n:ℝ)^2) (ht:∀x∉S,|h x-t|≤N/(n:ℝ)^2)
    (lip:∀x,|g x-h x|≤J*|s-t|) (st:|s-t|≤1/(n:ℝ)) :
    |∫x,f x*((g x-h x)-(s-t)) ∂Q| ≤ (2*N*A+B*(J+1)*L)/(n:ℝ)^3:=
  abs_integral_le_integral_abs.trans (ref_mean_abs bn jn nn fi fb fm rare gs ht lip st)

#print axioms ref_mean

end SelfNormalized.TwoRunBounds.Pop
end
