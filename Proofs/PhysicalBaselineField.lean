import JointPhysicalGaussian
import PhysicalOmissionPrice
import MixedRankTensor
open MeasureTheory Real Set Filter Finset Function Matrix
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

abbrev BaselineState (p:ℕ):=Nuisance p × Vec p × Vec p
def bScatter {p}(v:BaselineState p):Entries p:=fun i j=>
  v.1.1 i j+v.2.1 i*v.2.1 j+v.2.2 i*v.2.2 j
def bField {p}(q:Entries p×ℝ→ℝ)(v:BaselineState p):ℝ:=
  let S:=bScatter v
  normalized p (((fun i j=>sqrt (S i i)*v.1.2.1 i j*sqrt (S j j)),
    (fun i=>(v.2.1 i+v.2.2 i)/sqrt (S i i))),q (S,v.1.2.2))
def bAnchor {p}(e:Nuisance p):BaselineState p:=(e,0,0)
def bLeft (p:ℕ):Vec p→L[ℝ]BaselineState p:=
  (0:Vec p→L[ℝ]Nuisance p).prod ((ContinuousLinearMap.id ℝ (Vec p)).prod 0)
def bRight (p:ℕ):Vec p→L[ℝ]BaselineState p:=
  (0:Vec p→L[ℝ]Nuisance p).prod ((0:Vec p→L[ℝ]Vec p).prod (ContinuousLinearMap.id ℝ (Vec p)))

theorem bscatter_smooth (p r:ℕ):ContDiff ℝ r (bScatter (p:=p)):=by
  let E:=BaselineState p
  have rr:ContDiff ℝ r (fun v:E=>v.1.1):=contDiff_fst.comp contDiff_fst
  have x(i:Fin p):ContDiff ℝ r (fun v:E=>v.2.1 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  have y(i:Fin p):ContDiff ℝ r (fun v:E=>v.2.2 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)
  apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
  exact (((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp rr)).add ((x i).mul (x j))).add ((y i).mul (y j))

theorem bfield_smooth {p}(r:ℕ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)
    (dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)(qs:ContDiffAt ℝ r q (e.1,e.2.2)):
    ContDiffAt ℝ r (bField q) (bAnchor e):=by
  let E:=BaselineState p
  let b:=bAnchor e
  have sb:bScatter b=e.1:=by funext i j;simp [b,bScatter,bAnchor]
  have diag(i:Fin p):sqrt (bScatter b i i)=1:=by rw [sb,dg,sqrt_one]
  have sc(i:Fin p):ContDiffAt ℝ r (fun v:E=>sqrt (bScatter v i i)) b:=
    (((contDiff_apply ℝ ℝ i).comp ((contDiff_apply ℝ (Vec p) i).comp (bscatter_smooth p r))).contDiffAt.sqrt (by change bScatter b i i≠0;rw [sb,dg];norm_num))
  let P:=fun v:E=>fun (i j:Fin p)=>sqrt (bScatter v i i)*v.1.2.1 i j*sqrt (bScatter v j j)
  let m:=fun v:E=>fun i:Fin p=>(v.2.1 i+v.2.2 i)/sqrt (bScatter v i i)
  let rad:=fun v:E=>q (bScatter v,v.1.2.2)
  have sp:ContDiffAt ℝ r P b:=by
    apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
    have hs:ContDiff ℝ r (fun v:E=>v.1.2.1 i j):=(contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
    exact ((sc i).mul hs.contDiffAt).mul (sc j)
  have sm:ContDiffAt ℝ r m b:=by
    apply contDiffAt_pi.mpr;intro i
    have x:ContDiff ℝ r (fun v:E=>v.2.1 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
    have y:ContDiff ℝ r (fun v:E=>v.2.2 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)
    exact (x.add y).contDiffAt.div (sc i) (by rw [diag];norm_num)
  have sr:ContDiffAt ℝ r rad b:=by
    have d:ContDiff ℝ r (fun v:E=>(bScatter v,v.1.2.2)):=(bscatter_smooth p r).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    apply ContDiffAt.comp b _ d.contDiffAt
    simpa only [sb] using qs
  have pb:P b=e.2.1:=by funext i j;simp only [P,diag,one_mul,mul_one];rfl
  exact (normalized_smooth r ((P b,m b),rad b) (by change 0<Matrix.det (P b);rw [pb];exact det)).comp b ((sp.prodMk sm).prodMk sr)

/-- This is an identity for the actual moving-scatter Gaussian probability,
before taking either row derivative. It is insensitive to the high row marks. -/
theorem baseline_two_real_germ {p}(j C:ℝ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(x y:Vec p)
    (cont:ContinuousAt q (e.1,e.2.2))(pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C):
    (fun w:RowPlane=>referenceOrdinate j e.1 e.2.1 q e.2.2 C 0 0 0
      (((0,(chosenRow e.1 x 0 true,chosenRow e.1 y 0 true)),w.1),w.2))=ᶠ[𝓝 0]
    (fun w:RowPlane=>bField q (bAnchor e+w.1 • bLeft p x+w.2 • bRight p y)):=by
  let v:PairRow p:=(chosenRow e.1 x 0 true,chosenRow e.1 y 0 true)
  let b:=fun w:RowPlane=>bAnchor e+w.1 • bLeft p x+w.2 • bRight p y
  let S:=fun w:RowPlane=>(totalMark j e.1 (((0,v),w.1),w.2)).2.1
  have state(w:RowPlane):b w=(e,w.1 • x,w.2 • y):=by simp [b,bAnchor,bLeft,bRight,Prod.smul_mk,Prod.mk_add_mk]
  have scat(w:RowPlane):S w=bScatter (b w):=by
    rw [state];funext i l
    simp [v,S,totalMark,remainderScale,firstRow,secondRow,chosenRow,lowerScatter,bScatter];ring
  have sb:S 0=e.1:=by rw [scat,state];funext i l;simp [bScatter]
  have bc:Continuous b:= (continuous_const.add (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
  have cs:Continuous S:=by rw [show S=fun w=>bScatter (b w) from funext scat];exact (bscatter_smooth p 1).continuous.comp bc
  have lim:Tendsto (fun w:RowPlane=>(S w,e.2.2)) (𝓝 0) (𝓝 (e.1,e.2.2)):=by simpa only [sb] using (cs.prodMk continuous_const).continuousAt (x:=0) |>.tendsto
  have lim2:Tendsto (fun w:RowPlane=>q (S w,e.2.2)) (𝓝 0) (𝓝 (q (e.1,e.2.2))):=cont.tendsto.comp lim
  filter_upwards [lim2.eventually (Ioo_mem_nhds pos cap)] with w hw
  let W:PathDomain p:=(((0,v),w.1),w.2)
  let T:=totalMark j e.1 W
  have rad:min C (rawRadius q e.2.2 0 0 T.2.1 T.2.2.1 T.2.2.2)=q (S w,e.2.2):=by
    simpa [rawRadius,CubeTensorMoments.lin,CubeTensorMoments.bil,S,T,W] using min_eq_right hw.2.le
  have eq:=zero_ordinate_eq j e.1 e.2.1 q e.2.2 C 0 0 0 v w (rad ▸ hw.1)
  change referenceOrdinate j e.1 e.2.1 q e.2.2 C 0 0 0 W=bField q (b w)
  rw [eq,rad];unfold bField
  rw [←scat]
  have pa:pathQ j e.1 e.2.1 W=(fun i l=>sqrt (S w i i)*(b w).1.2.1 i l*sqrt (S w l l)):=by
    funext i l;simp [state,pathQ,W,remainderScale,S]
  have ma:pathMean j e.1 W=(fun i=>((b w).2.1 i+(b w).2.2 i)/sqrt (S w i i)):=by
    funext i;simp [state,pathMean,W,v,S,firstRow,secondRow,chosenRow]
  rw [pa,ma];simp [state]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.bfield_smooth
#print axioms SelfNormalized.CubeDensityChart.baseline_two_real_germ
