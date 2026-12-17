import UniformIntegratedResponse
import QuarticPhysicalChart
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 450000
set_option maxRecDepth 1600

/-- Gaussian y has the coordinates of the self-normalized numerator at fixed
raw second marks. The fitted width uses the empirical mean hU. -/
def gaussianChart {p:ℕ}(h a:ℝ)(s:Axes p)(y:Vec p):QChart p:=
  ((((h • uMark (s,y)),s.2),h),a)

theorem physical_reference_marks {p:ℕ}(h:ℝ)(s:Axes p)(hs:s.1=h^2)(y:Vec p):
    let d:QuarticData p:=(h • uMark (s,y),s.2)
    qscatter d=covMark (s,y) ∧ qthird h d=cubicMark (s,y) ∧ qfourth h d=quarticMark (s,y):=by
  intro d
  refine ⟨?_,?_,?_⟩
  · funext i j;simp only [qscatter,d,covMark,Pi.smul_apply,smul_eq_mul,hs];ring
  · funext i;simp only [qthird,d,cubicMark,Pi.smul_apply,smul_eq_mul,hs];ring
  · funext i;simp only [qfourth,d,quarticMark,Pi.smul_apply,smul_eq_mul,hs];ring

theorem reference_width_exact {p:ℕ}(h a:ℝ)(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(s:Axes p)(hs:s.1=h^2)(y:Vec p)(i:Fin p):
    qcalibratedWidth q c k g (gaussianChart h a s y) i=
      sqrt (s.2.1 i i)*jointRadius q c k g ((s,y),a):=by
  have ⟨S,T,V⟩:=physical_reference_marks h s hs y
  unfold qcalibratedWidth gaussianChart jointRadius
  dsimp only
  rw [S,T,V,hs]

theorem coord_bound_iff {p:ℕ}[NeZero p](x:Vec p)(t:ℝ):‖x‖≤t ↔ ∀i,|x i|≤t:=by
  constructor
  · intro h i;exact (norm_le_pi_norm x i).trans h
  · intro h
    let i:Fin p:=Classical.arbitrary _
    exact (pi_norm_le_iff_of_nonneg ((abs_nonneg (x i)).trans (h i))).mpr h

/-- No probability is lost at large Gaussian numerator values. Both the
continued and capped original events reject all points outside the same ball. -/
theorem bounded_extension_exact {p:ℕ}[NeZero p](h a C W:ℝ)(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(s:Axes p)(hs:s.1=h^2)(width:Vec p→Vec p)
    (rad:2*W≤C)(lo:∀i,1/2≤sqrt (s.2.1 i i))(cap:∀y i,width y i≤W)
    (agree:∀y∈closedBall (0:Vec p) C,width y=qcalibratedWidth q c k g (gaussianChart h a s y)):
    {y:Vec p|∀i,|uMark (s,y) i|≤width y i}=
      fittedRegion (physicalFit q a (fun S=>c (S,a)) (fun S=>k (S,a)) (fun S=>g (S,a))) C s:=by
  ext y
  have eq(i:Fin p):|uMark (s,y) i|=sqrt (s.2.1 i i)*|y i|:=by
    simp only [uMark,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  let r:=jointRadius q c k g ((s,y),a)
  have inside(hy:∀i,|uMark (s,y) i|≤width y i):‖y‖≤C:=by
    apply (coord_bound_iff _ _).2;intro i
    have h:=(hy i).trans (cap y i);rw [eq] at h
    have m:=mul_le_mul_of_nonneg_right (lo i) (abs_nonneg (y i))
    linarith only [rad,h,m]
  change (∀i,|uMark (s,y) i|≤width y i) ↔ ‖y‖≤min C r
  constructor
  · intro hy
    have ci:=inside hy
    have v:=agree y (mem_closedBall_zero_iff.mpr ci)
    refine le_min ci ((coord_bound_iff _ _).2 ?_)
    intro i
    have b:=hy i
    rw [v,reference_width_exact h a q c k g s hs y i,eq] at b
    exact le_of_mul_le_mul_left b (by linarith only [lo i])
  · intro hy i
    have v:=agree y (mem_closedBall_zero_iff.mpr (hy.trans (min_le_left _ _)))
    rw [v,reference_width_exact h a q c k g s hs y i,eq]
    exact mul_le_mul_of_nonneg_left (((coord_bound_iff y r).1 (hy.trans (min_le_right _ _))) i) (sqrt_nonneg _)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.bounded_extension_exact
