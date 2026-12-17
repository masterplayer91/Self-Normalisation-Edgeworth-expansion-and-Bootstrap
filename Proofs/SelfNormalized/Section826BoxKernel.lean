import SelfNormalized.Section826BoxProduct
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

variable {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {T:ℝ}

theorem KernelLaw.shift (q:KernelLaw n T w K) (y:NumSpace p):
    Integrable (fun u=>K (y-u)) volume ∧ (∫u,K (y-u))=1:=by
  have h: (∫u,K (y-u))=1:=(integral_sub_left_eq_self K volume y).trans q.mass
  exact ⟨by by_contra k;rw [integral_undef k] at h;norm_num at h,h⟩

theorem KernelLaw.small_set (q:KernelLaw n T w K) (y:NumSpace p)
    {S:Set (NumSpace p)} (sm:MeasurableSet S) (far:∀u∈S,1/(n:ℝ)^2≤‖y-u‖):
    (∫u in S,K (y-u))≤T/(n:ℝ)^2:=by
  let E:={z:NumSpace p|1/(n:ℝ)^2≤‖z‖}
  have em:MeasurableSet E:=measurableSet_le measurable_const measurable_id.norm
  have ti:Integrable (fun u=>(E.indicator K) (y-u)) volume:=by
    refine (q.shift y).1.mono' (((q.kc.measurable.indicator em).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    filter_upwards with u
    by_cases h:y-u∈E
    · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (q.nn _)]
    rw [indicator_of_not_mem h,norm_zero];exact q.nn _
  rw [←integral_indicator sm]
  refine (integral_mono ((q.shift y).1.indicator sm) ti ?_).trans ?_
  · intro u
    by_cases h:u∈S
    · simp only [indicator_of_mem h,indicator_of_mem (show y-u∈E from far u h),le_refl]
    rw [indicator_of_not_mem h]
    exact indicator_nonneg (fun _ _=>q.nn _) _
  rw [integral_sub_left_eq_self (E.indicator K) volume y,integral_indicator em]
  exact q.tail

theorem KernelLaw.box_unit (q:KernelLaw n T w K) (d y:NumSpace p):
    (∫u in Icc (-d) d,K (y-u))∈Icc (0:ℝ) 1:=by
  refine ⟨integral_nonneg (fun _=>q.nn _),?_⟩
  exact (setIntegral_le_integral (q.shift y).1 (ae_of_all _ fun _=>q.nn _)).trans_eq (q.shift y).2

theorem KernelLaw.box_low (q:KernelLaw n T w K) (d y:NumSpace p)
    (out:∀u∈Icc (-d) d,1/(n:ℝ)^2≤‖y-u‖):
    (∫u in Icc (-d) d,K (y-u))≤T/(n:ℝ)^2:=
  q.small_set y measurableSet_Icc out

theorem KernelLaw.box_high (q:KernelLaw n T w K) (d y:NumSpace p)
    (inside:∀u,‖y-u‖<1/(n:ℝ)^2 → u∈Icc (-d) d):
    1≤(∫u in Icc (-d) d,K (y-u))+T/(n:ℝ)^2:=by
  rw [←(q.shift y).2,←integral_add_compl (s:=Icc (-d) d) measurableSet_Icc (q.shift y).1]
  exact add_le_add le_rfl (q.small_set y measurableSet_Icc.compl
    (fun u h=>le_of_not_gt fun g=>h (inside u g)))

theorem trial_unit (q:KernelLaw n T w K) {χ:ScatterSpace p→ℝ}
    (clip:∀s,χ s∈Icc (0:ℝ) 1) (ψ:ScatterSpace p→NumSpace p) (z:RankPlane p):
    (bandTrial 4 n (boxProfile w χ ψ) z).re∈Icc (0:ℝ) 1:=by
  rw [box_identity q]
  obtain ⟨l,u⟩:=q.box_unit (ψ z.2) z.1
  exact ⟨mul_nonneg (clip _).1 l,mul_le_one₀ (clip _).2 l u⟩

#print axioms KernelLaw.box_high

end SelfNormalized.TwoRunBounds
end
