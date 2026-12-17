import ScatterCubeCritical
open MeasureTheory Real Metric Set Filter Finset
open scoped ContDiff Topology BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments EmpiricalGaussian EmpiricalCube

/-- Compact fixed-dimensional spectral class of raw scatters.  The polynomial
covariance constraint is written without division so its closedness is
valid on the full ambient space. -/
def scatterClass (p:ℕ)(v κ K η B:ℝ):Set (Model p):=
  {s | ‖s‖≤B ∧ η≤s.2.2 ∧ s.2.2≤1-η ∧ (∀i,v≤s.2.1 i i) ∧
    (∀ i j,((Matrix.of s.1)*(Matrix.of s.1).transpose) i j *
      (sqrt (s.2.1 i i)*sqrt (s.2.1 j j))=s.2.1 i j) ∧
    EmpiricalGaussian.spectrum ((Matrix.of s.1)*(Matrix.of s.1).transpose) κ K}

theorem compact_scatter (p:ℕ)(v κ K η B:ℝ):IsCompact (scatterClass p v κ K η B):=by
  let R:=fun s:Model p=>Matrix.of s.1*(Matrix.of s.1).transpose
  have co(i j:Fin p):Continuous (fun s:Model p=>R s i j):=by
    simp only [R,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply];fun_prop
  have bi(x:Vec p):Continuous (fun s:Model p=>GaussianOrthant.bil (R s) x x):=by
    simp only [R,GaussianOrthant.bil,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply];fun_prop
  have s0:IsClosed {s:Model p|‖s‖≤B}:=isClosed_le continuous_norm continuous_const
  have s1:IsClosed {s:Model p|η≤s.2.2}:=isClosed_le continuous_const (continuous_snd.comp continuous_snd)
  have s2:IsClosed {s:Model p|s.2.2≤1-η}:=isClosed_le (continuous_snd.comp continuous_snd) continuous_const
  have s3:IsClosed {s:Model p|∀i,v≤s.2.1 i i}:=by
    rw [setOf_forall];apply isClosed_iInter;intro i;apply isClosed_le continuous_const;fun_prop
  have s4:IsClosed {s:Model p|∀i j,R s i j*(sqrt (s.2.1 i i)*sqrt (s.2.1 j j))=s.2.1 i j}:=by
    simp only [setOf_forall];apply isClosed_iInter;intro i;apply isClosed_iInter;intro j
    apply isClosed_eq ((co i j).mul _);all_goals fun_prop
  have s5:IsClosed {s:Model p|EmpiricalGaussian.spectrum (R s) κ K}:=by
    simp only [EmpiricalGaussian.spectrum,setOf_forall];apply isClosed_iInter;intro x
    exact (isClosed_le continuous_const (bi x)).inter (isClosed_le (bi x) continuous_const)
  apply (isCompact_closedBall (0:Model p) B).of_isClosed_subset
  · exact s0.inter (s1.inter (s2.inter (s3.inter (s4.inter s5))))
  · intro s h;exact mem_closedBall_zero_iff.mpr h.1

theorem scatter_witness (p r:ℕ)(rp:1≤r){v κ K η B:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    {s:Model (p+1)}(hs:s∈scatterClass (p+1) v κ K η B):
    ContDiffAt ℝ r (scatterRadius (p+1)) s.2 ∧ scatterRadius (p+1) s.2=factorRadius (Matrix.of s.1) s.2.2:=by
  obtain ⟨_,al,au,diag,cov,sp⟩:=hs
  have pos(i):0<s.2.1 i i:=vp.trans_le (diag i)
  have cv:Matrix.of s.1*(Matrix.of s.1).transpose=Matrix.of (corrEntries s.2.1):=by
    ext i j;apply (eq_div_iff (mul_ne_zero (sqrt_pos.mpr (pos i)).ne' (sqrt_pos.mpr (pos j)).ne')).2
    exact cov i j
  exact scatter_smooth_gaussian p r rp _ _ pos cv kp Kp ep (ep.trans_le al) au sp

/-- All derivatives up through d of the same joint raw-scatter/central-level
function, uniformly including the Gaussian square-cube gradient and Hessian. -/
theorem uniform_scatter_jets (p d:ℕ){v κ K η B:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η):
    ∃C:ℝ,∀s∈scatterClass (p+1) v κ K η B,∀j≤d,‖iteratedFDeriv ℝ j (scatterRadius (p+1)) s.2‖≤C:=by
  let K₀:=scatterClass (p+1) v κ K η B
  have hk:IsCompact K₀:=compact_scatter _ _ _ _ _ _
  have bound(j:ℕ):∃C:ℝ,∀s∈K₀, ‖iteratedFDeriv ℝ j (scatterRadius (p+1)) s.2‖≤C:=by
    apply hk.exists_bound_of_continuousOn
    intro s hs
    have sm:ContDiffAt ℝ ((j+1):ℕ) (scatterRadius (p+1)) s.2:=
      (scatter_witness p (j+1) (by omega) vp kp Kp ep hs).1
    have c:=sm.iteratedFDeriv_right (m:=0) (i:=j) (by simp)
    exact (c.continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  choose D hD using bound
  refine ⟨∑j∈range (d+1),max (D j) 0,?_⟩
  intro s hs j hj
  exact (hD j s hs).trans ((le_max_left _ _).trans (single_le_sum (f:=fun j=>max (D j) 0)
    (fun j _=>le_max_right _ _) (mem_range.mpr (by omega))))
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_scatter_jets
