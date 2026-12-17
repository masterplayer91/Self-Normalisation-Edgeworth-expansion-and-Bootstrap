import FittedCubeProbability
import GaussianMarkChart
open MeasureTheory ProbabilityTheory Real Matrix Set Metric Finset Filter
open scoped Topology Matrix BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments CubeDensityChart OperatorCylinder GrowingGaussian

abbrev CubeJetDomain (p:ℕ):=(Entries p × ℝ) × Params p
def denom {p}(v:Params p)(i:Fin p):=sqrt (1+v (.inr i))
def tilted {p}(s:CubeJetDomain p):Entries p:=fun i j=>denom s.2 i*s.1.1 i j*denom s.2 j
def rawChart {p}(s:CubeJetDomain p):ℝ:=
  normalized p ((tilted s,fun i=>s.2 (.inl i)/denom s.2 i),s.1.2)

def rawGaussianMark {p}(w:List (Slot p))(s:CubeJetDomain p):ℝ:=
  match w with
  | []=>rawChart s
  | i::z=>fderiv ℝ (rawGaussianMark z) s (0,basisDir i)

private theorem det_tilt {p}(s:CubeJetDomain p)(dh:0<Matrix.det s.1.1)(pos:∀i,0<1+s.2 (.inr i)):
    0<Matrix.det (tilted s):=by
  have eq:Matrix.of (tilted s)=Matrix.diagonal (denom s.2)*Matrix.of s.1.1*Matrix.diagonal (denom s.2):=by
    ext i j;simp [tilted,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change 0<Matrix.det (Matrix.of (tilted s))
  rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  have d:0<∏i,denom s.2 i:=prod_pos (fun i _=>sqrt_pos.mpr (pos i))
  exact mul_pos (mul_pos d dh) d

theorem raw_chart_smooth {p}(r:ℕ)(s:CubeJetDomain p)(dh:0<Matrix.det s.1.1)(pos:∀i,0<1+s.2 (.inr i)):
    ContDiffAt ℝ r rawChart s:=by
  have v(j:Slot p):ContDiffAt ℝ r (fun s:CubeJetDomain p=>s.2 j) s:=((contDiff_apply ℝ ℝ j).comp contDiff_snd).contDiffAt
  have d(i):ContDiffAt ℝ r (fun s:CubeJetDomain p=>denom s.2 i) s:=
    (contDiffAt_const.add (v _)).sqrt (pos i).ne'
  have m(i j:Fin p):ContDiffAt ℝ r (fun s:CubeJetDomain p=>s.1.1 i j) s:=
    ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp contDiff_fst))).contDiffAt
  have h:ContDiffAt ℝ r tilted s:= contDiffAt_pi.mpr fun i=>contDiffAt_pi.mpr fun j=>((d i).mul (m i j)).mul (d j)
  have u:ContDiffAt ℝ r (fun s:CubeJetDomain p=>fun i:Fin p=>s.2 (.inl i)/denom s.2 i) s:=
    contDiffAt_pi.mpr fun i=>(v _).div (d i) (sqrt_pos.mpr (pos i)).ne'
  exact (normalized_smooth r _ (det_tilt s dh pos)).comp s ((h.prodMk u).prodMk (contDiff_snd.comp contDiff_fst).contDiffAt)

theorem raw_mark_smooth {p}(w:List (Slot p))(r:ℕ)(s:CubeJetDomain p)(dh:0<Matrix.det s.1.1)(pos:∀i,0<1+s.2 (.inr i)):
    ContDiffAt ℝ r (rawGaussianMark w) s:=by
  induction w generalizing r with
  | nil=>exact raw_chart_smooth r s dh pos
  | cons i w ih=>exact ((ih (r+1)).fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem actual_raw_chart {p}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1){t:ℝ}(tp:0<t)
    (v:Params p)(pos:∀i,0<1+v (.inr i)):gaussianBoundary A (cube t) v=rawChart ((H,t),v):=by
  let I:Entries p:=fun _ _=>1
  let L:Entries p:=fun i _=>v (.inr i)
  let u:Vec p:=fun i=>v (.inl i)
  have ps(i:Fin p):0<pathScatter I L 0 (1,0) i i:=by simpa [pathScatter,I,L] using pos i
  have eq:=physical_gaussian_probability A H iv I L 0 u 0 (1,0) ps tp
  have E:(cube (p:=p) t)=closedBall 0 t:=by ext y;rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty];rfl
  have hh:pathPrecision H I L 0 (1,0)=tilted ((H,t),v):=by funext i j;simp [pathPrecision,pathScatter,tilted,denom,I,L]
  have hu:pathShift I L 0 u 0 (1,0)=(fun i=>v (.inl i)/denom v i):=by funext i;simp [pathShift,pathScatter,denom,I,L,u]
  rw [hh,hu] at eq
  rw [E]
  simpa [rawChart,gaussianBoundary,mem_closedBall_zero_iff,tilted,denom,pathPrecision,pathScatter,pathShift,I,L,u,Matrix.mulVec,dotProduct] using eq

/-- Every nested numerator or denominator derivative of the original cube probability
is a jointly smooth finite-dimensional Gaussian mark in the inverse covariance and radius. -/
theorem true_raw_mark {p}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)
    (w:List (Slot p))(v:Params p)(pos:∀i,0<1+v (.inr i)):
    evalWord (gaussianBoundary A (cube t)) w v=rawGaussianMark w ((H,t),v):=by
  induction w generalizing v with
  | nil=>exact actual_raw_chart A H iv tp v pos
  | cons i w ih=>
    let X:CubeJetDomain p:=((H,t),v)
    have sm:=raw_mark_smooth w 1 X dh pos
    let wp(q:ℝ):CubeJetDomain p:=((H,t),move v i q)
    let b:Entries p × ℝ:=(H,t)
    have L:HasDerivAt wp (0,basisDir i) 0:=(hasDerivAt_const (0:ℝ) b).prodMk (move_diff v i 0)
    have z:wp 0=X:=by simp [wp,X,move]
    have d:HasFDerivAt (rawGaussianMark w) (fderiv ℝ (rawGaussianMark w) X) (wp 0):=z ▸ (sm.differentiableAt le_rfl).hasFDerivAt
    have ps:∀ᶠ q:ℝ in 𝓝 0,∀k:Fin p,0<1+move v i q (.inr k):=by
      apply Filter.eventually_all.mpr;intro k
      have C:ContinuousAt (fun q:ℝ=>1+move v i q (.inr k)) 0:=continuousAt_const.add (((continuous_apply _).continuousAt).comp (move_diff v i 0).continuousAt)
      exact C.eventually (lt_mem_nhds (by simpa [move] using pos k))
    have eq:(fun q:ℝ=>evalWord (gaussianBoundary A (cube t)) w (move v i q))=ᶠ[𝓝 0]
              (fun q=>rawGaussianMark w (wp q)):=by
      filter_upwards [ps] with q h;exact ih _ h
    simp only [evalWord,partialSlot,update_move,eq.deriv_eq]
    exact (d.comp_hasDerivAt 0 L).deriv

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.true_raw_mark
