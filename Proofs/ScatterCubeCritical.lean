import CompactCubeJets
import EmpiricalGaussianCritical
open MeasureTheory Real Metric Set Filter Finset
open scoped ContDiff Topology BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments EmpiricalGaussian EmpiricalCube

def corrEntries {p:ℕ}(S:Entries p):Entries p:=standardized (Matrix.of S)
def invEntries {p:ℕ}(S:Entries p):Entries p:= ((Matrix.of S)⁻¹ : Mat p)
def scatterRadius (p:ℕ)(w:Entries p×ℝ):ℝ:=canonical p (invEntries (corrEntries w.1),w.2)

theorem det_smooth (p r:ℕ):ContDiff ℝ r (fun S:Entries p=>Matrix.det (Matrix.of S)):=by
  simp only [Matrix.det_apply',Matrix.of_apply];apply ContDiff.sum;intro σ _
  apply ContDiff.mul contDiff_const;apply contDiff_prod;intro i _
  exact (contDiff_apply ℝ ℝ i).comp (contDiff_apply ℝ (Vec p) (σ i))

theorem inv_smooth {p:ℕ}(r:ℕ){S:Entries p}(sn:(Matrix.of S).det≠0):
    ContDiffAt ℝ r invEntries S:=by
  have det:=det_smooth p r
  apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
  have U:ContDiff ℝ r (fun W:Entries p => (fun k l => ((Matrix.of W).updateRow j (Pi.single i (1:ℝ))) k l):Entries p→Entries p):=by
    apply contDiff_pi.mpr;intro k;apply contDiff_pi.mpr;intro l
    by_cases h:k=j
    · simp only [Matrix.updateRow_apply,h,if_true];exact contDiff_const
    · simp only [Matrix.updateRow_apply,h,if_false,Matrix.of_apply];exact (contDiff_apply ℝ ℝ l).comp (contDiff_apply ℝ (Vec p) k)
  have t:ContDiffAt ℝ r (fun W:Entries p=>(Matrix.of W).det⁻¹ * ((Matrix.of W).updateRow j (Pi.single i (1:ℝ))).det) S:=
    (det.contDiffAt.inv sn).mul (det.comp U).contDiffAt
  simpa only [invEntries,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply] using t

theorem corr_smooth {p:ℕ}(r:ℕ){S:Entries p}(positive:∀i,0<S i i):ContDiffAt ℝ r corrEntries S:=by
  have ev(i j:Fin p):ContDiffAt ℝ r (fun W:Entries p=>W i j) S:=
    ((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec p) i)).contDiffAt
  apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
  exact (ev i j).div (((ev i i).sqrt (positive i).ne').mul ((ev j j).sqrt (positive j).ne'))
    (mul_ne_zero (sqrt_pos.mpr (positive i)).ne' (sqrt_pos.mpr (positive j)).ne')

/-- The true Gaussian critical value as a smooth function of the raw
scatter and central level.  The spectral bounds are on the correlation,
before inversion; the factor witnesses merely identify its Gaussian law. -/
theorem scatter_smooth_gaussian (p r:ℕ)(rp:1≤r)(A:Mat (p+1))(S:Entries (p+1))
    (pos:∀i,0<S i i)(cov:A*A.transpose=Matrix.of (corrEntries S))
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(ap:0<a)(au:a≤1-η)
    (sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K):
    ContDiffAt ℝ r (scatterRadius (p+1)) (S,a) ∧ scatterRadius (p+1) (S,a)=factorRadius A a:=by
  let R:=A*A.transpose
  have sy(i j:Fin (p+1)):R i j=R j i:=by simp [R,Matrix.mul_apply,mul_comm]
  obtain ⟨iv,_,lo,hi⟩:=GaussianOrthant.covariance_precision_bounds R sy kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  have dt:R.det≠0:=by
    have q:=congrArg Matrix.det iv
    simp only [Matrix.det_mul,Matrix.det_one] at q
    intro e;rw [e,mul_zero] at q;exact zero_ne_one q
  have dg(i:Fin (p+1)):R i i=1:=by
    change (A*A.transpose) i i=1;rw [cov];simp only [corrEntries,standardized,Matrix.of_apply]
    rw [←sq,sq_sqrt (pos i).le,div_self (pos i).ne']
  have h:=canonical_smooth_gaussian p r rp A R⁻¹ dg iv (inv_pos.mpr Kp) (inv_pos.mpr kp).le ep ap au lo hi
  have cv:R=Matrix.of (corrEntries S):=cov
  rw [cv] at dt h
  refine ⟨h.1.comp (S,a) ?_,h.2⟩
  exact (((inv_smooth r dt).comp S (corr_smooth r pos)).comp (S,a) contDiffAt_fst).prodMk contDiffAt_snd
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.scatter_smooth_gaussian
