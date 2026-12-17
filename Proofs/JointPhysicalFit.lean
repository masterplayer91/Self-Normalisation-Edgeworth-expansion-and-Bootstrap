import FiniteFittedResponse
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1000000
set_option maxRecDepth 2300

abbrev FisherState (p:ℕ) := Entries p×ℝ
abbrev RankInput (p:ℕ) := (Axes p×Vec p)×ℝ

def jointRadius {p:ℕ}(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(w:RankInput p):ℝ:=
  let s:=(covMark w.1,w.2)
  q (s.1,w.2+(w.1.1.1*c s+lin (k s) (quarticMark w.1)+
       CubeTensorMoments.bil (g s) (cubicMark w.1) (cubicMark w.1)))

theorem joint_radius_at_anchor {p:ℕ}(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(R:Entries p)(a:ℝ)(y:Vec p):
    jointRadius q c k g ((baseAxes R,y),a)=q (R,a):=by
  obtain ⟨cov,tri,quad⟩:=marks_at_base R y
  simp [jointRadius,cov,tri,quad,show (baseAxes R).1=0 from rfl,lin,CubeTensorMoments.bil]

theorem joint_radius_continuous {p:ℕ}(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)
    (qc:Continuous q)(cc:Continuous c)(kc:∀j,Continuous (fun s=>k s j))(gc:∀i j,Continuous (fun s=>g s i j)):
    Continuous (jointRadius q c k g):=by
  have s:Continuous (covMark (p:=p)):=by
    unfold covMark uMark;fun_prop
  have t:Continuous (cubicMark (p:=p)):=by unfold cubicMark uMark;fun_prop
  have v:Continuous (quarticMark (p:=p)):=by unfold quarticMark uMark;dsimp only;fun_prop
  let u:=fun w:RankInput p=>(covMark w.1,w.2)
  have U:Continuous u:=(s.comp continuous_fst).prodMk continuous_snd
  unfold jointRadius lin CubeTensorMoments.bil
  apply qc.comp;apply Continuous.prodMk (s.comp continuous_fst)
  apply continuous_snd.add;apply Continuous.add;apply Continuous.add
  · exact ((continuous_fst.comp continuous_fst).comp continuous_fst).mul (cc.comp U)
  · apply continuous_finset_sum;intro j _;exact ((kc j).comp U).mul (((continuous_apply j).comp v).comp continuous_fst)
  · apply continuous_finset_sum;intro i _;apply continuous_finset_sum;intro j _
    exact (((gc i j).comp U).mul (((continuous_apply i).comp t).comp continuous_fst)).mul
      (((continuous_apply j).comp t).comp continuous_fst)

theorem joint_radius_smooth {p:ℕ}(r:ℕ)(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(R:Entries p)(a:ℝ)(pos:∀i,0<R i i)
    (qr:ContDiffAt ℝ r q (R,a))(cr:ContDiffAt ℝ r c (R,a))
    (kr:∀j,ContDiffAt ℝ r (fun s=>k s j) (R,a))(gr:∀i j,ContDiffAt ℝ r (fun s=>g s i j) (R,a))
    (y:Vec p):ContDiffAt ℝ r (jointRadius q c k g) ((baseAxes R,y),a):=by
  let w:RankInput p:=((baseAxes R,y),a)
  let u:=fun w:RankInput p=>(covMark w.1,w.2)
  have z:=marks_at_base R y
  have e:u w=(R,a):=Prod.ext z.1 rfl
  have ⟨S,T,V⟩:=marks_regular r R pos y
  have ev {m:ℕ}(j:Slots p m):ContDiff ℝ r (fun t:Tensor p m=>t j):=contDiff_apply ℝ ℝ j
  have U:ContDiffAt ℝ r u w:=(S.comp w contDiffAt_fst).prodMk contDiffAt_snd
  let off:=fun w:RankInput p=>w.1.1.1*c (u w)+lin (k (u w)) (quarticMark w.1)+CubeTensorMoments.bil (g (u w)) (cubicMark w.1) (cubicMark w.1)
  have tri(j:Slots p 3):ContDiffAt ℝ r (fun x:RankInput p=>cubicMark x.1 j) w:=
    ((ev j).contDiffAt.comp (baseAxes R,y) T).comp w contDiffAt_fst
  have O:ContDiffAt ℝ r off w:=by
    unfold off lin CubeTensorMoments.bil
    apply ContDiffAt.add;apply ContDiffAt.add
    · exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffAt).mul ((e ▸ cr).comp w U)
    · apply ContDiffAt.sum;intro j _
      exact ((e ▸ kr j).comp w U).mul (((ev j).contDiffAt.comp _ V).comp w contDiffAt_fst)
    · apply ContDiffAt.sum;intro i _;apply ContDiffAt.sum;intro j _
      exact (((e ▸ gr i j).comp w U).mul (tri i)).mul (tri j)
  have o:off w=0:=by simp [off,w,show (baseAxes R).1=0 from rfl,z.2.1,z.2.2,lin,CubeTensorMoments.bil]
  have h:(covMark w.1,w.2+off w)=(R,a):=by rw [o,add_zero];exact e
  have sc:ContDiffAt ℝ r (fun x:RankInput p=>covMark x.1) w:=S.comp w contDiffAt_fst
  exact (h ▸ qr).comp w (sc.prodMk (contDiffAt_snd.add O))

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.joint_radius_smooth
