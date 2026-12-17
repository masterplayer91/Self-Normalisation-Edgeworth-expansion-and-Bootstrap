import NativeCubeInterpolation
open Real Filter Set MeasureTheory Metric Function Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

/-- The finite-omission chart uses z=h² and the physical, scaled raw
scatter, third and fourth mark. Centering is performed on these marks. -/
abbrev Axes (p:ℕ):= ℝ × Entries p × Tensor p 3 × Tensor p 4
def baseAxes (R:Entries p):Axes p:=(0,R,0,0)
def uMark (w:Axes p×Vec p)(i:Fin p):ℝ:=sqrt (w.1.2.1 i i)*w.2 i
def covMark (w:Axes p×Vec p):Entries p:=fun i j=>w.1.2.1 i j-w.1.1*uMark w i*uMark w j
def pick3 (i j k:Fin p):Slots p 3:=![i,j,k]
def cubicMark (w:Axes p×Vec p):Tensor p 3:=fun j=>
  w.1.2.2.1 j - w.1.1*(uMark w (j 0)*w.1.2.1 (j 1) (j 2)+
    uMark w (j 1)*w.1.2.1 (j 0) (j 2)+uMark w (j 2)*w.1.2.1 (j 0) (j 1))+
    2*w.1.1^2*uMark w (j 0)*uMark w (j 1)*uMark w (j 2)
def quarticMark (w:Axes p×Vec p):Tensor p 4:=fun j=>
  let u:=uMark w;let z:=w.1.1;let s:=w.1.2.1;let t:=fun a b c=>w.1.2.2.1 (pick3 a b c)
  let i:=j 0;let a:=j 1;let b:=j 2;let c:=j 3
  w.1.2.2.2 j-z*(u i*t a b c+u a*t i b c+u b*t i a c+u c*t i a b)+
    z^2*(u i*u a*s b c+u i*u b*s a c+u i*u c*s a b+u a*u b*s i c+u a*u c*s i b+u b*u c*s i a)-
    3*z^3*u i*u a*u b*u c

theorem marks_at_base {p:ℕ}(R:Entries p)(x:Vec p):
    covMark (baseAxes R,x)=R ∧ cubicMark (baseAxes R,x)=0 ∧ quarticMark (baseAxes R,x)=0:=by
  refine ⟨?_,?_,?_⟩
  · funext i j;simp [baseAxes,covMark]
  · funext j;simp [baseAxes,cubicMark]
  · funext j;simp [baseAxes,quarticMark]

theorem marks_regular {p:ℕ}(r:ℕ)(R:Entries p)(pos:∀i,0<R i i)(x:Vec p):
    ContDiffAt ℝ r covMark (baseAxes R,x) ∧ ContDiffAt ℝ r cubicMark (baseAxes R,x) ∧ ContDiffAt ℝ r quarticMark (baseAxes R,x):=by
  let w:Axes p×Vec p:=(baseAxes R,x)
  have z:ContDiffAt ℝ r (fun w:Axes p×Vec p=>w.1.1) w:=(contDiff_fst.comp contDiff_fst).contDiffAt
  have cv(i j:Fin p):ContDiffAt ℝ r (fun w:Axes p×Vec p=>w.1.2.1 i j) w:=
    ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))).contDiffAt
  have t(i:Slots p 3):ContDiffAt ℝ r (fun w:Axes p×Vec p=>w.1.2.2.1 i) w:=
    ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).contDiffAt
  have v(i:Slots p 4):ContDiffAt ℝ r (fun w:Axes p×Vec p=>w.1.2.2.2 i) w:=
    ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).contDiffAt
  have u(i:Fin p):ContDiffAt ℝ r (fun w:Axes p×Vec p=>uMark w i) w:=
    ((cv i i).sqrt (pos i).ne').mul (((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffAt)
  constructor
  · apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
    exact (cv i j).sub ((z.mul (u i)).mul (u j))
  constructor
  · apply contDiffAt_pi.mpr;intro j;unfold cubicMark
    repeat' first | assumption | apply v | apply u | apply cv | apply t | apply z | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.mul | apply ContDiffAt.pow | exact contDiffAt_const
  · apply contDiffAt_pi.mpr;intro j;unfold quarticMark
    dsimp only
    repeat' first | assumption | apply v | apply u | apply cv | apply t | apply z | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.mul | apply ContDiffAt.pow | exact contDiffAt_const
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.marks_regular
