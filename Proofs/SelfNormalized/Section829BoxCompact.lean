import SelfNormalized.Section826ChartWidth
import SelfNormalized.Section829BoxPath
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

theorem box_chart_convex (R:Entries p) (η ε:ℝ):Convex ℝ (chartSet R η ε):=by
  have eq:chartSet R η ε=((Metric.closedBall R ε) ×ˢ (Icc η (1-η))) ∩
      {u:Entries p×ℝ|∀i j,u.1 i j=u.1 j i}:=by
    ext u;simp only [chartSet,mem_setOf_eq,mem_inter_iff,mem_prod,Metric.mem_closedBall,
      dist_eq_norm,and_assoc]
  rw [eq]
  refine ((convex_closedBall R ε).prod (convex_Icc _ _)).inter ?_
  intro x hx y hy a b _ _ _ i j
  simp only [Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,hx i j,hy i j]

/-- Value, derivative and derivative variation on the compact set of
positive-definite symmetric arguments to the Gaussian width chart. -/
structure BoxChart (R:Entries p) (η ε L:ℝ):Prop where
  pos:1≤L
  diff:∀u∈chartSet R η ε,∀i,
    DifferentiableAt ℝ (widthChart i) u
  range:∀u∈chartSet R η ε,∀i,
    widthChart i u∈Icc (η/(16*p)) L
  slope:∀u∈chartSet R η ε,∀i,
    ‖fderiv ℝ (widthChart i) u‖≤L
  lip:∀u∈chartSet R η ε,∀v∈chartSet R η ε,∀i,
    |widthChart i u-widthChart i v|≤L*‖u-v‖
  slide:∀u∈chartSet R η ε,∀v∈chartSet R η ε,∀i,
    ‖fderiv ℝ (widthChart i) u-fderiv ℝ (widthChart i) v‖≤L*‖u-v‖

theorem box_chart [NeZero p] (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (en:0≤ε) (es:ε≤1/2) (small:36*(p:ℝ)*ε≤κ/2) (ep:0<η):
    ∃L:ℝ,BoxChart R η ε L:=by
  obtain ⟨H,hn,jets⟩:=cor.jet kp up en es small ep 2
  let L:=1+H
  have hi:H≤L:=by unfold L;linarith
  have sm (u)(hu:u∈chartSet R η ε)(i:Fin p):ContDiffAt ℝ 2 (widthChart i) u:=
    (cor.chart kp up en es small ep hu.2.1 hu.2.2 hu.1 i (m:=2) (by decide)).1
  have df (u)(hu:u∈chartSet R η ε)(i:Fin p):DifferentiableAt ℝ (widthChart i) u:=
    (sm u hu i).differentiableAt (by norm_num)
  have dd (u)(hu:u∈chartSet R η ε)(i:Fin p):DifferentiableAt ℝ (fderiv ℝ (widthChart i)) u:=
    ((sm u hu i).fderiv_right (m:=1) le_rfl).differentiableAt le_rfl
  have sl (u)(hu:u∈chartSet R η ε)(i:Fin p):‖fderiv ℝ (widthChart i) u‖≤L:=by
    have h:‖iteratedFDeriv ℝ 0 (fderiv ℝ (widthChart i)) u‖≤L:=by
      rw [norm_iteratedFDeriv_fderiv]
      exact (jets _ hu i _ (by decide)).trans hi
    rwa [norm_iteratedFDeriv_zero] at h
  have sec (u)(hu:u∈chartSet R η ε)(i:Fin p):
      ‖fderiv ℝ (fderiv ℝ (widthChart i)) u‖≤L:=by
    have h:‖iteratedFDeriv ℝ 0 (fderiv ℝ (fderiv ℝ (widthChart i))) u‖≤L:=by
      rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact (jets _ hu i _ (by decide)).trans hi
    rwa [norm_iteratedFDeriv_zero] at h
  have cv:=box_chart_convex R η ε
  refine ⟨L,le_add_of_nonneg_right hn,df,?_,sl,?_,?_⟩
  · intro u hu i
    have z:=jets u hu i 0 (by decide)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at z
    exact ⟨(cor.chart kp up en es small ep hu.2.1 hu.2.2 hu.1 i (m:=2) (by decide)).2.2,
      (le_abs_self _).trans (z.trans hi)⟩
  · intro u hu v hv i
    rw [←Real.norm_eq_abs]
    exact cv.norm_image_sub_le_of_norm_fderiv_le
      (fun a ha=>df _ ha i) (fun a ha=>sl _ ha i) hv hu
  · intro u hu v hv i
    exact cv.norm_image_sub_le_of_norm_fderiv_le
      (fun a ha=>dd _ ha i) (fun a ha=>sec _ ha i) hv hu

end SelfNormalized.TwoRunBounds.Pop
end
