import FiniteMarkedFamily
import FittedCubeProbability
open MeasureTheory ProbabilityTheory Real Matrix Set Metric Finset
open scoped Matrix BigOperators ContDiff Pointwise Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments

def gaussianKernel {p:ℕ}(H:Entries p)(v y:Vec p):ℝ:=
  sqrt (Matrix.det H)/standardMass p * shape H (y-v)

theorem gaussian_kernel_region {p:ℕ}(A H:Mat p)(iv:H*(A*A.transpose)=1)(v:Vec p)(U:Set (Vec p))(mu:MeasurableSet U):
    gaussianBoundary A ((fun y=>y+v)⁻¹' U) 0=∫y in U,gaussianKernel H v y:=by
  have mt:MeasurableSet ((fun y=>y+v)⁻¹' U):=mu.preimage (by fun_prop)
  rw [PositiveScalar.gaussianBoundary_precision A H iv _ mt]
  change (∫y in (fun y=>y+v) ⁻¹' U,shape H y)/(∫y,shape H y)=_
  have tr:(∫y in (fun y=>y+v) ⁻¹' U,shape H y)=∫y in U,shape H (y-v):=by
    have h:=(measurePreserving_add_right (volume:Measure (Vec p)) v).setIntegral_preimage_emb
      ((MeasurableEquiv.addRight v).measurableEmbedding) (fun (y:Vec p)=>shape H (y-v)) U
    simpa only [add_sub_cancel_right] using h
  have DT:=congrArg Matrix.det iv
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at DT
  have an:A.det≠0:=by intro z;rw [z] at DT;norm_num at DT
  have dh:H.det=(A.det^2)⁻¹:=by field_simp [an];simpa [pow_two] using DT
  have ds:Real.sqrt H.det=|A.det|⁻¹:=by rw [dh,Real.sqrt_inv,Real.sqrt_sq_eq_abs]
  rw [tr,gaussian_normalizer A H iv]
  unfold gaussianKernel
  rw [integral_const_mul,ds];ring

theorem kernel_continuous {p:ℕ}(H:Entries p)(v:Vec p):Continuous (gaussianKernel H v):=by
  unfold gaussianKernel shape GaussianOrthant.bil
  fun_prop

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem kernel_local {p r:ℕ}(H:E→Entries p)(v:E→Vec p)(b:E)(hd:0<Matrix.det (H b))
    (hs:ContDiffAt ℝ r H b)(vs:ContDiffAt ℝ r v b)(y:Vec p):
    ContDiffAt ℝ r (fun w:Vec p×E=>gaussianKernel (H w.2) (v w.2) w.1) (y,b):=by
  let w:Vec p×E:=(y,b)
  have hm:ContDiffAt ℝ r (fun w:Vec p×E=>H w.2) w:=hs.comp w contDiffAt_snd
  have h(i j:Fin p):ContDiffAt ℝ r (fun w:Vec p×E=>H w.2 i j) w:=
    (contDiff_apply ℝ ℝ j).contDiffAt.comp w ((contDiff_apply ℝ (Vec p) i).contDiffAt.comp w hm)
  have vc(i:Fin p):ContDiffAt ℝ r (fun w:Vec p×E=>(w.1-v w.2) i) w:=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp w (contDiffAt_fst.sub (vs.comp w contDiffAt_snd))
  have d:ContDiffAt ℝ r (fun w:Vec p×E=>Matrix.det (H w.2)) w:=by
    simp only [Matrix.det_apply']
    apply ContDiffAt.sum;intro σ _
    apply ContDiffAt.mul contDiffAt_const
    exact contDiffAt_prod (fun _ _=>h _ _)
  unfold gaussianKernel shape GaussianOrthant.bil
  exact ((d.sqrt hd.ne').div_const _).mul (((ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>(vc i).mul ((h i j).mul (vc j))))).neg.div_const (2:ℝ)).exp)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.gaussian_kernel_region
#print axioms SelfNormalized.CubeDensityChart.kernel_local
