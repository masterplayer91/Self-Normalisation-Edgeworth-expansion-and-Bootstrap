import CompactGaussianIntegral
import GaussianLevelResponse
open MeasureTheory ProbabilityTheory Set Finset Real Matrix
open scoped BigOperators Topology ContDiff Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalCube

abbrev Entries (p:ℕ):=Fin p→Fin p→ℝ
abbrev Mat (p:ℕ):=Matrix (Fin p) (Fin p) ℝ
def standardMass (p:ℕ):ℝ:=∫y:Vec p,exp (-(∑i,(y i)^2)/2)
def shape {p:ℕ}(H:Mat p)(y:Vec p):ℝ:=exp (-(GaussianOrthant.bil H y y)/2)

theorem gaussian_normalizer {p:ℕ}(A H:Mat p)(iv:H*(A*A.transpose)=1):
    (∫y,shape H y)=|A.det| * standardMass p:=by
  let N:=A.transpose*H
  have h1:(H*A)*A.transpose=1:=by rw [Matrix.mul_assoc];exact iv
  have h2:A.transpose*(H*A)=1:=Matrix.mul_eq_one_comm.mp h1
  have h3:N*A=1:=by dsimp [N];rw [Matrix.mul_assoc];exact h2
  let e:Vec p≃L[ℝ]Vec p:=(Matrix.toLin'OfInv h3 (Matrix.mul_eq_one_comm.mp h3)).toContinuousLinearEquiv
  have et(x:Vec p):e x=A.mulVec x:=rfl
  have quad(x:Vec p):GaussianOrthant.bil H (e x) (e x)=∑i,(x i)^2:=by
    rw [et,show GaussianOrthant.bil H (A.mulVec x) (A.mulVec x)= dotProduct (A.mulVec x) (H.mulVec (A.mulVec x)) by simp [GaussianOrthant.bil,Matrix.mulVec,dotProduct,Finset.mul_sum]]
    rw [←Matrix.vecMul_transpose,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec]
    change x ⬝ᵥ ((N*A).mulVec x)=_;rw [h3];simp [dotProduct,pow_two]
  have deter:LinearMap.det (e:Vec p→ₗ[ℝ]Vec p)=A.det:=LinearMap.det_toLin' A
  have AN:A.det≠0:=by rw [←deter];exact e.toLinearEquiv.isUnit_det'.ne_zero
  have map:Measure.map e (volume:Measure (Vec p))=ENNReal.ofReal |A.det⁻¹| • volume:=by
    have q:=Measure.map_linearMap_addHaar_eq_smul_addHaar (volume:Measure (Vec p)) e.toLinearEquiv.isUnit_det'.ne_zero
    rw [←deter];exact q
  have ch: (∫y,shape H (e y))= ∫z,shape H z ∂Measure.map e (volume:Measure (Vec p)) :=
    (integral_map_equiv e.toHomeomorph.toMeasurableEquiv (shape H)).symm
  rw [map,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at ch
  simp only [shape,quad] at ch
  change standardMass p=|A.det⁻¹| * ∫z,shape H z at ch
  rw [ch,abs_inv,←mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr AN),one_mul]

def normalized (p:ℕ)(q:(Entries p × Vec p) × ℝ):ℝ:=
  q.2^p * Real.sqrt (Matrix.det q.1.1)/standardMass p *
    ∫u in Metric.closedBall (0:Vec p) 1,shape q.1.1 (q.2 • u-q.1.2)

theorem compact_part (p:ℕ)(r:ℕ):
    ContDiff ℝ r (fun q:(Entries p×Vec p)×ℝ=>∫u in Metric.closedBall (0:Vec p) 1, shape q.1.1 (q.2 • u-q.1.2)):=by
  apply CubeTensorMoments.compact_parametric volume _ (isCompact_closedBall (0:Vec p) 1) r (fun x:Vec p × ((Entries p×Vec p)×ℝ)=>shape x.2.1.1 (x.2.2 • x.1-x.2.1.2))
  let D:=Vec p × ((Entries p×Vec p)×ℝ)
  have v:ContDiff ℝ r (fun x:D=>x.2.2 • x.1-x.2.1.2):=
    ((contDiff_snd.comp contDiff_snd).smul contDiff_fst).sub (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  have vc(i:Fin p):ContDiff ℝ r (fun x:D=>(x.2.2 • x.1-x.2.1.2) i):=(contDiff_apply ℝ ℝ i).comp v
  have b(i j:Fin p):ContDiff ℝ r (fun x:D=>x.2.1.1 i j):=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)))
  unfold shape GaussianOrthant.bil
  exact ((ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>(vc i).mul ((b i j).mul (vc j))))).neg.div_const (2:ℝ)).exp

theorem normalized_smooth {p:ℕ}(r:ℕ)(q:(Entries p×Vec p)×ℝ) (hp:0<(Matrix.det q.1.1)):
    ContDiffAt ℝ r (normalized p) q:=by
  unfold normalized
  apply ContDiffAt.mul _ (compact_part p r).contDiffAt
  apply ContDiffAt.div_const
  apply ContDiffAt.mul
  · exact contDiffAt_snd.pow _
  · have d:ContDiff ℝ r (fun y:(Entries p×Vec p)×ℝ=>Matrix.det y.1.1):=by
      simp only [Matrix.det_apply']
      apply ContDiff.sum;intro σ _
      apply ContDiff.mul contDiff_const
      apply contDiff_prod;intro i _
      exact (contDiff_apply ℝ ℝ i).comp ((contDiff_apply ℝ (Vec p) (σ i)).comp (contDiff_fst.comp contDiff_fst))
    exact d.contDiffAt.sqrt hp.ne'

private theorem cube_ball {p:ℕ} [NeZero p](t:ℝ):cube (p:=p) t=Metric.closedBall 0 t:=by
  ext x;rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty];rfl

/-- The smooth chart (including its normalizer) is the actual Gaussian
cube probability. The covariance factor is used only to identify the law;
all variation of this chart is through the precision, shift and radius. -/
theorem gaussian_cube_chart {p:ℕ} [NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1){t:ℝ}(tp:0<t):
    gaussianBoundary A (cube t) 0=normalized p ((H,0),t):=by
  rw [cube_ball,PositiveScalar.gaussianBoundary_precision A H iv _ (Metric.isClosed_closedBall.measurableSet)]
  change (∫y in Metric.closedBall (0:Vec p) t,shape H y)/(∫y,shape H y)=_
  have sp:(t • Metric.closedBall (0:Vec p) (1:ℝ))=Metric.closedBall 0 t:=by
    rw [_root_.smul_closedBall' tp.ne' (0:Vec p) 1];simp [Real.norm_eq_abs,abs_of_pos tp]
  have c:=(volume:Measure (Vec p)).setIntegral_comp_smul_of_pos (shape H) (Metric.closedBall (0:Vec p) (1:ℝ)) tp
  simp only [sp,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,smul_eq_mul] at c
  have DT:=congrArg Matrix.det iv
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at DT
  have an:A.det≠0:=by intro z;rw [z] at DT;norm_num at DT
  have dh:H.det=(A.det^2)⁻¹:=by field_simp [an]; simpa [pow_two] using DT
  have ds:Real.sqrt H.det=|A.det|⁻¹:=by rw [dh,Real.sqrt_inv,Real.sqrt_sq_eq_abs]
  unfold normalized
  simp only [zero_sub,sub_zero]
  rw [c,gaussian_normalizer A H iv,ds]
  ring_nf
  rw [mul_assoc _ (t ^ p),←mul_pow,mul_inv_cancel₀ tp.ne',one_pow,mul_one]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.gaussian_cube_chart
