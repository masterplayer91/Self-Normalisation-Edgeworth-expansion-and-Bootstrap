import SelfNormalized.Section829BoxCompact
import SelfNormalized.Section829BoxArgument
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

theorem BoxChart.joint (h:BoxChart R η (4*D) L)
    (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    {t s:ScatterSpace p} (ht:‖t‖≤3*D) (hs:‖s‖≤3*D)
    {a b:ℝ} (ha:a∈Icc η (1-η)) (hb:b∈Icc η (1-η)) (i:degreeSlots p 1):
    |chartWidth x a t i-chartWidth x b s i|≤L*(‖t-s‖+|a-b|):=
  (h.lip _ (boxArg_mem near ht ha) _ (boxArg_mem near hs hb) ((linearEquiv p).symm i)).trans
    (mul_le_mul_of_nonneg_left (boxArg_dist x t s a b) (zero_le_one.trans h.pos))

theorem BoxChart.path (h:BoxChart R η (4*D) L) (ep:0<η)
    (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    {t:ScatterSpace p} (ht:‖t‖≤3*D):
    WidthPath (fun a=>chartWidth x a t) η (1-η) L:=by
  have ok (a) (ha:a∈Icc η (1-η)):=boxArg_mem near ht ha
  constructor
  · intro a ha i
    obtain ⟨lb,ub⟩:=h.range _ (ok a ha) ((linearEquiv p).symm i)
    exact ⟨le_trans (by positivity) lb,ub⟩
  intro i
  let j:Fin p:=(linearEquiv p).symm i
  let e:Entries p×ℝ:=(0,1)
  have ne:‖e‖=1:=by simp [e,Prod.norm_def]
  let F:=fun a=>fderiv ℝ (widthChart j) (boxArg x t a)
  refine ⟨fun a=>F a e,?_,?_,?_⟩
  · intro a ha
    exact (h.diff _ (ok a ha) j).hasFDerivAt.comp_hasDerivAt a (boxArg_deriv x t a)
  · intro a ha
    have v:=(F a).le_opNorm e
    rw [ne,mul_one,Real.norm_eq_abs] at v
    exact v.trans (h.slope _ (ok a ha) j)
  intro a ha b hb
  have sl:‖F a-F b‖≤L*‖boxArg x t a-boxArg x t b‖:=
    h.slide _ (ok a ha) _ (ok b hb) j
  have v:=(F a-F b).le_opNorm e
  rw [ne,mul_one,ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at v
  refine v.trans (sl.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.pos)))
  simpa using boxArg_dist x t t a b

/-- One common chart constant works for all admissible references, all
sample sizes and the full scatter support of the localization. -/
theorem chart_paths [NeZero p] (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2) (ep:0<η):
    ∃L:ℝ,1≤L ∧ ∀{n:ℕ}(x:Rows n p),‖scatterEntry (normalizedRows x)-R‖≤D →
      (∀t:ScatterSpace p,‖t‖≤3*D → WidthPath (fun a=>chartWidth x a t) η (1-η) L) ∧
      (∀t:ScatterSpace p,‖t‖≤3*D → ∀s:ScatterSpace p,‖s‖≤3*D →
        ∀a∈Icc η (1-η),∀b∈Icc η (1-η),∀i,
        |chartWidth x a t i-chartWidth x b s i|≤L*(‖t-s‖+|a-b|)):=by
  obtain ⟨L,hl⟩:=box_chart cor kp up (by positivity) ds small ep
  exact ⟨L,hl.pos,fun x near=>⟨fun _ ht=>hl.path ep near ht,
    fun _ ht _ hs _ ha _ hb=>hl.joint near ht hs ha hb⟩⟩

#print axioms chart_paths
#print axioms WidthPath.compensated

end SelfNormalized.TwoRunBounds.Pop
end
