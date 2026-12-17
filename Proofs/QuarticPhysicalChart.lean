import CubePhysicalMarks
import FiniteCubeProbability
import CompactPhysicalFit
open Real MeasureTheory Finset Set
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
abbrev QuarticData (p:ℕ):=Vec p×Entries p×Tensor p 3×Tensor p 4
abbrev QChart (p:ℕ):=(QuarticData p×ℝ)×ℝ
def obsData {p n:ℕ}(h:ℝ)(x:Rows n p):QuarticData p:=
  (fun i=>h*U h x i,V₂ h x,fun j=>V₃ h x (j 0) (j 1) (j 2),fun j=>V₄ h x (j 0) (j 1) (j 2) (j 3))
def qscatter {p:ℕ}(d:QuarticData p):Entries p:=fun i j=>d.2.1 i j-d.1 i*d.1 j
def qthird {p:ℕ}(h:ℝ)(d:QuarticData p):Tensor p 3:=fun l=>
  let m:=d.1;let S:=d.2.1;let i:=l 0;let j:=l 1;let k:=l 2
  d.2.2.1 l-h*(m i*S j k+m j*S i k+m k*S i j)+2*h*m i*m j*m k
def qfourth {p:ℕ}(h:ℝ)(d:QuarticData p):Tensor p 4:=fun l=>
  let m:=d.1;let S:=d.2.1;let T:=fun i j k=>d.2.2.1 (pick3 i j k)
  let i:=l 0;let j:=l 1;let k:=l 2;let v:=l 3
  d.2.2.2 l-h*(m i*T j k v+m j*T i k v+m k*T i j v+m v*T i j k)+
    h^2*(m i*m j*S k v+m i*m k*S j v+m i*m v*S j k+m j*m k*S i v+m j*m v*S i k+m k*m v*S i j)-
    3*h^2*m i*m j*m k*m v

/-- This coordinate system feeds only the sample mean to the fitted part
of the test. No inverse powers of h occur, even at h=0. -/
theorem observed_centered_chart {p n:ℕ}[NeZero n](h:ℝ)(x:Rows n p)(scale:(n:ℝ)*h^2=1):
    qscatter (obsData h x)=m2 (centered x) ∧
    qthird h (obsData h x)=(fun j=>h*m3 (centered x) (j 0) (j 1) (j 2)) ∧
    qfourth h (obsData h x)=(fun j=>h^2*m4 (centered x) (j 0) (j 1) (j 2) (j 3)):=by
  constructor
  · funext i j;rw [physical2 h x scale];dsimp only [qscatter,obsData];ring
  constructor
  · funext l;rw [physical3 h x scale];dsimp only [qthird,obsData];ring
  · funext l;rw [physical4 h x scale];dsimp [qfourth,obsData,pick3];ring

def qcalibratedWidth {p:ℕ}(q:Entries p×ℝ→ℝ)(c:Entries p×ℝ→ℝ)
    (k:Entries p×ℝ→Tensor p 4)(g:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)(w:QChart p):Vec p:=fun i=>
  let d:=w.1.1;let h:=w.1.2;let a:=w.2;let S:=qscatter d;let m:=qthird h d
  sqrt (d.2.1 i i)*q (S,a+(h^2*c (S,a)+lin (k (S,a)) (qfourth h d)+CubeTensorMoments.bil (g (S,a)) m m))

theorem chart_marks_smooth {p:ℕ}(r:ℕ):
    ContDiff ℝ r (fun w:QChart p=>qscatter w.1.1) ∧
    ContDiff ℝ r (fun w:QChart p=>qthird w.1.2 w.1.1) ∧
    ContDiff ℝ r (fun w:QChart p=>qfourth w.1.2 w.1.1):=by
  have h:ContDiff ℝ r (fun w:QChart p=>w.1.2):=contDiff_snd.comp contDiff_fst
  have d:ContDiff ℝ r (fun w:QChart p=>w.1.1):=contDiff_fst.comp contDiff_fst
  have m(i:Fin p):ContDiff ℝ r (fun w:QChart p=>w.1.1.1 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp d)
  have S(i j:Fin p):ContDiff ℝ r (fun w:QChart p=>w.1.1.2.1 i j):=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp (contDiff_snd.comp d)))
  have T(l:Slots p 3):ContDiff ℝ r (fun w:QChart p=>w.1.1.2.2.1 l):=
    (contDiff_apply ℝ ℝ l).comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp d)))
  have V(l:Slots p 4):ContDiff ℝ r (fun w:QChart p=>w.1.1.2.2.2 l):=
    (contDiff_apply ℝ ℝ l).comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp d)))
  constructor
  · apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
    exact (S i j).sub ((m i).mul (m j))
  constructor
  · apply contDiff_pi.mpr;intro l;unfold qthird;dsimp only
    repeat' first | apply h | apply m | apply S | apply T | apply ContDiff.neg | apply ContDiff.pow | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | exact contDiff_const
  · apply contDiff_pi.mpr;intro l;unfold qfourth;dsimp only
    repeat' first | apply h | apply m | apply S | apply T | apply V | apply ContDiff.neg | apply ContDiff.pow | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | exact contDiff_const

def anchorChart {p:ℕ}(R:Entries p)(a:ℝ):QChart p:=(((0,R,0,0),0),a)
theorem quartic_width_smooth_at_anchor {p:ℕ}(r:ℕ)(q c:Entries p×ℝ→ℝ)
    (k:Entries p×ℝ→Tensor p 4)(g:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)(R:Entries p)(a:ℝ)
    (pos:∀i,0<R i i)(qs:ContDiffAt ℝ r q (R,a))(cs:ContDiffAt ℝ r c (R,a))
    (ks:∀j,ContDiffAt ℝ r (fun u=>k u j) (R,a))(gs:∀i j,ContDiffAt ℝ r (fun u=>g u i j) (R,a)):
    ContDiffAt ℝ r (qcalibratedWidth q c k g) (anchorChart R a):=by
  let w:=anchorChart R a
  let state:=fun z:QChart p=>(qscatter z.1.1,z.2)
  let off:=fun z:QChart p=>z.1.2^2*c (state z)+lin (k (state z)) (qfourth z.1.2 z.1.1)+
     CubeTensorMoments.bil (g (state z)) (qthird z.1.2 z.1.1) (qthird z.1.2 z.1.1)
  obtain ⟨M,T,V⟩:=chart_marks_smooth (p:=p) r
  have sr:ContDiff ℝ r state:=M.prodMk contDiff_snd
  have sw:state w=(R,a):=by ext <;> simp [state,w,anchorChart,qscatter]
  have oc:ContDiffAt ℝ r off w:=by
    unfold off lin CubeTensorMoments.bil
    apply ContDiffAt.add
    · apply ContDiffAt.add
      · exact ((contDiff_snd.comp contDiff_fst).contDiffAt.pow 2).mul ((sw ▸ cs).comp w sr.contDiffAt)
      · apply ContDiffAt.sum;intro j _;exact ((sw ▸ ks j).comp w sr.contDiffAt).mul (((contDiff_apply ℝ ℝ j).comp V).contDiffAt)
    · apply ContDiffAt.sum;intro i _;apply ContDiffAt.sum;intro j _
      exact (((sw ▸ gs i j).comp w sr.contDiffAt).mul (((contDiff_apply ℝ ℝ i).comp T).contDiffAt)).mul (((contDiff_apply ℝ ℝ j).comp T).contDiffAt)
  have zero:off w=0:=by simp [off,w,anchorChart,qthird,qfourth,lin,CubeTensorMoments.bil]
  let arg:=fun z:QChart p=>(qscatter z.1.1,z.2+off z)
  have ar:ContDiffAt ℝ r arg w:=M.contDiffAt.prodMk (contDiff_snd.contDiffAt.add oc)
  have aw:arg w=(R,a):=by dsimp only [arg];rw [zero,add_zero];exact sw
  apply contDiffAt_pi.mpr;intro i
  have d:ContDiff ℝ r (fun w:QChart p=>w.1.1):=contDiff_fst.comp contDiff_fst
  have S:ContDiff ℝ r (fun w:QChart p=>w.1.1.2.1 i i):=
    (contDiff_apply ℝ ℝ i).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp (contDiff_snd.comp d)))
  exact (S.contDiffAt.sqrt (pos i).ne').mul ((aw ▸ qs).comp w ar)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.quartic_width_smooth_at_anchor
