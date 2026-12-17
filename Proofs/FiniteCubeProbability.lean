import FinitePhysicalMarks
open Real Filter Set MeasureTheory Metric Function Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

def levelOffset {p:ℕ}(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(w:Axes p×Vec p):ℝ:=
  w.1.1*k0 (covMark w)+lin (k (covMark w)) (quarticMark w)+
    CubeTensorMoments.bil (g (covMark w)) (cubicMark w) (cubicMark w)

theorem offset_base {p:ℕ}(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(R:Entries p)(x:Vec p):
    levelOffset k0 k g (baseAxes R,x)=0:=by
  obtain ⟨s,t,v⟩:=marks_at_base R x
  unfold levelOffset
  rw [s,t,v];simp [baseAxes,lin,CubeTensorMoments.bil]

theorem levels_measurable {p:ℕ}(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (s0:Measurable k0)(sk:∀c,Measurable (fun S=>k S c))(sg:∀c d,Measurable (fun S=>g S c d)):
    Measurable (covMark (p:=p)) ∧ Measurable (levelOffset k0 k g):=by
  have f(i:Fin p):Continuous (fun w:Axes p×Vec p=>uMark w i):=by unfold uMark;fun_prop
  have s:Continuous (covMark (p:=p)):=continuous_pi (fun i=>continuous_pi (fun j=>by unfold covMark;fun_prop))
  have t(i:Slots p 3):Continuous (fun w:Axes p×Vec p=>cubicMark w i):=by unfold cubicMark;fun_prop
  have v(i:Slots p 4):Continuous (fun w:Axes p×Vec p=>quarticMark w i):=by unfold quarticMark;dsimp only;fun_prop
  refine ⟨s.measurable,?_⟩
  unfold levelOffset lin CubeTensorMoments.bil
  apply Measurable.add
  · apply Measurable.add
    · exact (measurable_fst.comp measurable_fst).mul (s0.comp s.measurable)
    · exact Finset.measurable_sum _ (fun c _=>((sk c).comp s.measurable).mul (v c).measurable)
  · exact Finset.measurable_sum _ (fun c _=>Finset.measurable_sum _ (fun d _=>(((sg c d).comp s.measurable).mul (t c).measurable).mul (t d).measurable))

theorem offset_regular {p:ℕ}(r:ℕ)(R:Entries p)(pos:∀i,0<R i i)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (s0:ContDiffAt ℝ r k0 R)(sk:∀c,ContDiffAt ℝ r (fun S=>k S c) R)(sg:∀c d,ContDiffAt ℝ r (fun S=>g S c d) R)
    (x:Vec p):ContDiffAt ℝ r (levelOffset k0 k g) (baseAxes R,x):=by
  let w:Axes p×Vec p:=(baseAxes R,x)
  obtain ⟨s,t,v⟩:=marks_regular r R pos x
  have sw:covMark w=R:=(marks_at_base R x).1
  have ev {d:ℕ}(i:Slots p d):ContDiff ℝ r (fun V:Tensor p d=>V i):=contDiff_apply ℝ ℝ _
  unfold levelOffset lin CubeTensorMoments.bil
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · exact ((contDiff_fst.comp contDiff_fst).contDiffAt).mul ((sw ▸ s0).comp w s)
    · exact ContDiffAt.sum (fun c _=>((sw ▸ sk c).comp w s).mul ((ev c).contDiffAt.comp _ v))
  · exact ContDiffAt.sum (fun c _=>ContDiffAt.sum (fun d _=>(((sw ▸ sg c d).comp w s).mul ((ev c).contDiffAt.comp _ t)).mul ((ev d).contDiffAt.comp _ t)))

def physicalFit {p:ℕ}(q:Entries p×ℝ→ℝ)(a:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(w:Axes p×Vec p):ℝ:=
  q (covMark w,a+levelOffset k0 k g w)

/-- A finite variance-omission Gaussian reference ordinate evaluated on
the actual cube boundary, with all fitted raw second, third, and fourth
marks formed from the same physical numerator. -/
theorem finite_physical_probability (p r:ℕ)(r1:1≤r)(R:Entries (p+1))(pos:∀i,0<R i i)
    (a:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qm:Measurable q)(s0:Measurable k0)(sk:∀c,Measurable (fun S=>k S c))(sg:∀c d,Measurable (fun S=>g S c d))
    (qr:ContDiffAt ℝ r q (R,a))(r0:ContDiffAt ℝ r k0 R)
    (rk:∀c,ContDiffAt ℝ r (fun S=>k S c) R)(rg:∀c d,ContDiffAt ℝ r (fun S=>g S c d) R)
    {C:ℝ}(qp:0<q (R,a))(qc:q (R,a)<C)
    (density:Vec (p+1)×Axes (p+1)→ℝ)(ds:∀w,Continuous (fun y=>density (y,w)))
    (db:∀y,ContDiffAt ℝ r density (y,baseAxes R)):
    ContDiffAt ℝ r (fun w=>∫y in fittedRegion (physicalFit q a k0 k g) C w,density (y,w)) (baseAxes R):=by
  obtain ⟨sm,om⟩:=levels_measurable k0 k g s0 sk sg
  have m:Measurable (physicalFit q a k0 k g):=qm.comp (sm.prodMk (measurable_const.add om))
  apply native_cube_smooth p r r1 _ m density ds (baseAxes R) qp qc
  · intro x;simp [physicalFit,offset_base,(marks_at_base R x).1]
  · intro x _
    have s:ContDiffAt ℝ r (fun w=>(covMark w,a+levelOffset k0 k g w)) (baseAxes R,x):=
      (marks_regular r R pos x).1.prodMk (contDiffAt_const.add (offset_regular r R pos k0 k g r0 rk rg x))
    have b:(covMark (baseAxes R,x),a+levelOffset k0 k g (baseAxes R,x))=(R,a):=by simp [(marks_at_base R x).1,offset_base]
    exact (b ▸ qr).comp (baseAxes R,x) s
  · exact db
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.finite_physical_probability
