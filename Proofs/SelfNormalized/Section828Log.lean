import SelfNormalized.Section826BoxProduct
import SelfNormalized.Section828LogSegment
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1200000
variable {Q:ℝ}
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws

theorem log_box_int (p:ℕ) (qn:0≤Q):
    IntegrableOn (fun s:NumSpace p=>∏j,1/(1+|s j|)) {s|‖s‖≤Q}:=by
  have ci:Continuous (fun s:NumSpace p=>∏j,1/(1+|s j|)):=by
    apply continuous_finset_prod
    intro j _
    exact continuous_const.div (continuous_const.add (continuous_apply j).abs)
      (fun s=>by positivity)
  have cc:IsCompact {s:NumSpace p|‖s‖≤Q}:=by
    simpa [Metric.closedBall] using isCompact_closedBall (0:NumSpace p) Q
  exact ci.continuousOn.integrableOn_compact cc

/-- The sup-norm frequency box factorizes without an ambient volume
loss, including when the indexing set is empty. -/
theorem log_box (p:ℕ) (qn:0≤Q):
    (∫s:NumSpace p in {s|‖s‖≤Q},∏j,1/(1+|s j|))=
      (2*log (1+Q))^(Fintype.card (degreeSlots p 1)):=by
  let f:ℝ→ℝ:=(Icc (-Q) Q).indicator (fun x:ℝ=>1/(1+|x|))
  have e:(∫x,f x)=2*log (1+Q):=by
    rw [show f=(Icc (-Q) Q).indicator (fun x:ℝ=>1/(1+|x|)) from rfl,
      integral_indicator measurableSet_Icc,log_segment qn]
  rw [←integral_indicator (measurableSet_le measurable_norm measurable_const),←e,
    ←integral_fintype_prod_eq_pow (degreeSlots p 1) f]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h:‖s‖≤Q
  · rw [indicator_of_mem (show s∈{s:NumSpace p|‖s‖≤Q} from h)]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hg:s j∈Icc (-Q) Q:=abs_le.mp (by
      simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm s j).trans h))
    exact (indicator_of_mem hg (fun x:ℝ=>1/(1+|x|))).symm
  rw [indicator_of_not_mem (show s∉{s:NumSpace p|‖s‖≤Q} from h)]
  rw [pi_norm_le_iff_of_nonneg qn] at h
  obtain ⟨j,hj⟩:=not_forall.mp h
  have e':s j∉Icc (-Q) Q:=fun hh=>hj (by rw [Real.norm_eq_abs];exact abs_le.mpr hh)
  exact (Finset.prod_eq_zero (Finset.mem_univ j) (show f (s j)=0 from indicator_of_not_mem e' (fun x:ℝ=>1/(1+|x|)))).symm

def logBoxCost (p:ℕ):ℝ:=Nat.factorial (Fintype.card (degreeSlots p 1))
theorem logBoxCost_pos (p:ℕ):0<logBoxCost p:=by unfold logBoxCost;positivity

theorem log_box_bound (p:ℕ) (qn:0≤Q):
    (1+Q)^2*(∫s:NumSpace p in {s|‖s‖≤Q},∏j,1/(1+|s j|))≤
      logBoxCost p*(1+Q)^4:=by
  rw [log_box p qn]
  exact (mul_le_mul_of_nonneg_left (log_factorial _ qn) (sq_nonneg _)).trans_eq
    (by unfold logBoxCost;ring)

#print axioms log_box_bound

end SelfNormalized.TwoRunBounds.Pop
end
