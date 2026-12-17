import CanonicalGaussianRadius
open MeasureTheory Real Metric Set Filter Finset
open scoped ContDiff Topology BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments EmpiricalGaussian EmpiricalCube

/-- The shift variable in the smooth cube chart is the physical numerator
translation. Thus its Taylor coefficients are derivatives of Gaussian event
probabilities and not those of a surrogate smoothing function. -/
theorem shifted_gaussian_cube (p:ℕ)(A H:Mat p)(iv:H*(A*A.transpose)=1)(v:Vec p){t:ℝ}(tp:0<t):
    gaussianBoundary A ((fun y=>y+v)⁻¹' closedBall 0 t) 0=normalized p ((H,v),t):=by
  let T:=closedBall (0:Vec p) t
  let S:=closedBall (0:Vec p) (1:ℝ)
  have mt:MeasurableSet ((fun y=>y+v) ⁻¹' T):=Metric.isClosed_closedBall.measurableSet.preimage (by fun_prop)
  rw [PositiveScalar.gaussianBoundary_precision A H iv _ mt]
  change (∫y in (fun y=>y+v) ⁻¹' T,shape H y)/(∫y,shape H y)=_
  have tr:(∫y in (fun y=>y+v) ⁻¹' T,shape H y)=∫y in T,shape H (y-v):=by
    have h:=(measurePreserving_add_right (volume:Measure (Vec p)) v).setIntegral_preimage_emb
      ((MeasurableEquiv.addRight v).measurableEmbedding) (fun (y:Vec p)=>shape H (y-v)) T
    simpa only [add_sub_cancel_right] using h
  have sp:t • S=T:=by
    dsimp [S,T];rw [_root_.smul_closedBall' tp.ne' (0:Vec p) 1];simp [Real.norm_eq_abs,abs_of_pos tp]
  have sc:=(volume:Measure (Vec p)).setIntegral_comp_smul_of_pos (fun y=>shape H (y-v)) S tp
  simp only [sp,Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,smul_eq_mul] at sc
  have DT:=congrArg Matrix.det iv
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at DT
  have an:A.det≠0:=by intro z;rw [z] at DT;norm_num at DT
  have dh:H.det=(A.det^2)⁻¹:=by field_simp [an]; simpa [pow_two] using DT
  have ds:Real.sqrt H.det=|A.det|⁻¹:=by rw [dh,Real.sqrt_inv,Real.sqrt_sq_eq_abs]
  unfold normalized
  change _=t^p*sqrt H.det/standardMass p * ∫y in S, shape H (t • y-v)
  rw [tr,sc,gaussian_normalizer A H iv,ds]
  ring_nf
  rw [mul_assoc _ (t ^ p),←mul_pow,mul_inv_cancel₀ tp.ne',one_pow,mul_one]
  simp only [sub_eq_add_neg,add_comm (-v)];ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.shifted_gaussian_cube
