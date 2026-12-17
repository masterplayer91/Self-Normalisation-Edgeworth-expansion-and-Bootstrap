import EdgeQuarticChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder

/-- Raw scatter/level/scaled cubic, followed by raw mean and inverse root n. -/
abbrev Whole (p:ℕ):=FitState p×(Vec p×ℝ)
def centerState {p:ℕ}(q:Whole p):FitState p:=
  (((fun i j=>q.1.1.1 i j-q.2.1 i*q.2.1 j),q.1.1.2),fun i j k=>q.1.2 i j k-
      q.2.2*(q.2.1 i*q.1.1.1 j k+q.2.1 j*q.1.1.1 i k+q.2.1 k*q.1.1.1 i j)+
      (2*q.2.2)*q.2.1 i*q.2.1 j*q.2.1 k)
def correctedFace {p:ℕ}(double:Bool)(j:Fin p)(q:Whole p):ℝ:=
 sqrt (q.1.1.1 j j)*(upperScatterRadius (centerState q).1+(if double then doubleCubic else quantCubic) (centerState q))

theorem smooth_center_state (p r:ℕ):ContDiff ℝ r (centerState (p:=p)):=by
  have V(i j:Fin p):ContDiff ℝ r (fun q:Whole p=>q.1.1.1 i j):=
    (((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec p) i)).comp (contDiff_fst.comp contDiff_fst)).comp contDiff_fst
  have W(i j k:Fin p):ContDiff ℝ r (fun q:Whole p=>q.1.2 i j k):=
    ((((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Vec p) j).comp (contDiff_apply ℝ (Entries p) i))).comp contDiff_snd).comp contDiff_fst)
  have m(i:Fin p):ContDiff ℝ r (fun q:Whole p=>q.2.1 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  have h:ContDiff ℝ r (fun q:Whole p=>q.2.2):=contDiff_snd.comp contDiff_snd
  apply ContDiff.prodMk
  · apply ContDiff.prodMk
    · exact contDiff_pi.mpr (fun i=>contDiff_pi.mpr (fun j=>(V i j).sub ((m i).mul (m j))))
    · exact contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  · apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j;apply contDiff_pi.mpr;intro k
    exact ((W i j k).sub (h.mul ((((m i).mul (V j k)).add ((m j).mul (V i k))).add ((m k).mul (V i j))))).add
      ((((contDiff_const.mul h).mul (m i)).mul (m j)).mul (m k))

theorem center_base {p:ℕ}(s:Entries p×ℝ)(T:Tensor3 p)(h:ℝ):centerState ((s,T),(0,h))=(s,T):=by
  ext <;> simp [centerState]

theorem correct_smooth {p:ℕ}(r:ℕ)(A:M (p+1))(S:Entries (p+1))(d:∀i,0<S i i)
    (g:gram A=Matrix.of (CubeDensityChart.corrEntries S)){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))(T:Tensor3 (p+1))(h:ℝ)(double:Bool)(j:Fin (p+1)):
    ContDiffAt ℝ r (correctedFace double j) (((S,a),T),(0,h)):=by
  let s:Whole (p+1):=(((S,a),T),(0,h))
  have V:ContDiffAt ℝ r (fun q:Whole (p+1)=>q.1.1.1 j j) s:=
    ((((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec (p+1)) j)).comp (contDiff_fst.comp contDiff_fst)).comp contDiff_fst).contDiffAt
  have C:ContDiffAt ℝ r centerState s:=(smooth_center_state (p+1) r).contDiffAt
  have eq:centerState s=((S,a),T):=center_base _ _ _
  have rank:ContDiffAt ℝ r upperScatterRadius (S,a):=(scatterRadius_smooth (r+1) (by omega) A S d g kp Kp sp ep eu ha).1.of_le (by simp)
  have rank':ContDiffAt ℝ r (fun q:Whole (p+1)=>upperScatterRadius (centerState q).1) s:=
    ContDiffAt.comp (g:=upperScatterRadius) (f:=fun q:Whole (p+1)=>(centerState q).1) s (by change ContDiffAt ℝ r upperScatterRadius (centerState s).1;rw [eq];exact rank) (contDiffAt_fst.comp s C)
  obtain ⟨_,Q,_,D⟩:=cubic_coefficients_smooth r A S d g kp Kp sp ep eu ha T
  have F:ContDiffAt ℝ r (if double then doubleCubic else quantCubic) (centerState s):=by rw [eq];cases double <;> assumption
  exact (V.sqrt (d j).ne').mul (rank'.add (ContDiffAt.comp (g:=if double then doubleCubic else quantCubic) (f:=centerState) s F C))

def faceCenters (p:ℕ)(κ K η B W H:ℝ):Set (Whole p):=
   (spectralClass p κ K η B ×ˢ closedBall (0:Tensor3 p) W) ×ˢ (({(0:Vec p)}:Set (Vec p)) ×ˢ Icc (-H) H)

/-- Uniform Taylor bound for the actual corrected numerator face as a
function of (V,m,W), retaining its finite-sample cubically centered fit.
Both algorithms are covered by the Boolean index. -/
theorem corrected_taylor (p:ℕ){κ K η B W H:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(double:Bool)(j:Fin (p+1)):
  ∃d C:ℝ,0<d ∧ 0≤C ∧ ∀q∈faceCenters (p+1) κ K η B W H,‖fderiv ℝ (correctedFace double j) q‖≤C ∧
   ∀u:Whole (p+1),‖u‖≤d → |correctedFace double j (q+u)-correctedFace double j q-(fderiv ℝ (correctedFace double j) q) u|≤C*‖u‖^2:=by
  have hk:IsCompact (faceCenters (p+1) κ K η B W H):=((spectralClass_compact ..).prod (isCompact_closedBall _ _)).prod (isCompact_singleton.prod isCompact_Icc)
  apply compact_taylor _ _ hk
  rintro ⟨⟨⟨S,a⟩,T⟩,m,h⟩ ⟨⟨⟨_,ha,sy,dg,sp⟩,_⟩,mz,_⟩
  obtain rfl:m=0:=mz
  change (∀i,S i i=1) at dg
  let R:=Matrix.of S;let A:=factorOf R
  have g:gram A=R:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun k l=>sy l k)) kp.le sp)
  have d0(i):0<S i i:=by rw [dg];norm_num
  have corr:gram A=Matrix.of (CubeDensityChart.corrEntries S):=by rw [g];ext i k;change S i k=S i k/(sqrt (S i i)*sqrt (S k k));simp [dg]
  exact correct_smooth 2 A S d0 corr kp Kp (g ▸ sp) ep eu ha T h double j

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.corrected_taylor
