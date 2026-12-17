import PriceVariation
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder
open GaussianOrthant (bil covariance_precision_bounds)
def tangent {p:ℕ}(C B:M p):M p:=B*C.transpose+C*B.transpose

theorem gram_expand {p:ℕ}(C B:M p)(t:ℝ):
    gram (C+t • B)=gram C + t • tangent C B + t^2 • gram B:=by
  simp only [gram,tangent,Matrix.transpose_add,Matrix.transpose_smul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,pow_two]
  abel

theorem gaussian_factor {p:ℕ}(C:M p)(σ:ℝ): ∃D:M p,gram D=gram C+Matrix.diagonal (fun _=>σ^2):=by
  have ps:(gram C+Matrix.diagonal (fun _=>σ^2)).PosSemidef:=by
    constructor
    · change (gram C+Matrix.diagonal (fun _=>σ^2)).conjTranspose=_
      rw [Matrix.conjTranspose_eq_transpose_of_trivial];simp [gram,Matrix.transpose_add,Matrix.transpose_mul]
    · intro z
      rw [show star z=z from star_trivial z,Matrix.add_mulVec,dotProduct_add,gram,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
      apply add_nonneg
      · exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
      · simp only [Matrix.mulVec_diagonal,dotProduct];apply Finset.sum_nonneg;intro i _;nlinarith [sq_nonneg (σ*z i)]
  refine ⟨ps.sqrt,?_⟩
  have sym:ps.sqrt.transpose=ps.sqrt:=by rw [←Matrix.conjTranspose_eq_transpose_of_trivial];exact ps.posSemidef_sqrt.1
  change ps.sqrt*ps.sqrt.transpose=gram C+_;rw [sym,ps.sqrt_mul_self]

theorem full_factor_path {p:ℕ}(C B:M p)(σ:ℝ):∃D:ℝ→M p,∀t,gram (D t)=gram (C+t • B)+Matrix.diagonal (fun _=>σ^2):=by
  choose D h using fun t:ℝ=>gaussian_factor (C+t • B) σ
  exact ⟨D,h⟩

/-- Every symmetric covariance tangent is realized with a strictly positive
independent Gaussian component; the required change in the residual factor
is obtained by a single inverse. -/
theorem realize_tangent {p:ℕ}(A H:M p)(sym:H.transpose=H){κ K:ℝ}(kp:0<κ)(sp:spectrum (gram A) κ K):
    ∃(σ:ℝ)(C B:M p),0<σ ∧ gram A=gram C+Matrix.diagonal (fun _=>σ^2) ∧ tangent C B=H:=by
  let l:=κ/2
  have lp:0<l:=half_pos kp
  let σ:=sqrt l
  have ss:σ^2=l:=sq_sqrt lp.le
  have hbil(Q:M p)(z:Vec p):bil Q z z=dotProduct z (Q.mulVec z):=by simp [bil,Matrix.mulVec,dotProduct,Finset.mul_sum]
  have low(z:Vec p):l*(∑i,(z i)^2)≤dotProduct z ((A*A.transpose).mulVec z):=by
    rw [←hbil]
    exact (mul_le_mul_of_nonneg_right (by dsimp [l];linarith: l≤κ) (Finset.sum_nonneg (fun i _=>sq_nonneg (z i)))).trans ((sp z).1)
  obtain ⟨C,fc⟩:=exists_residual_factor A low
  have gramEq:gram A=gram C+Matrix.diagonal (fun _=>l):=fc
  have diag(z:Vec p):bil (gram A) z z=bil (gram C) z z+l*qsize z:=by
    rw [gramEq,hbil,hbil,Matrix.add_mulVec,dotProduct_add]
    congr 1;simp [Matrix.mulVec_diagonal,dotProduct,qsize,Finset.mul_sum,pow_two,mul_left_comm,mul_assoc]
  have inj:Function.Injective C.transpose.mulVec:=by
    intro x y xy
    let z:=x-y
    have zC:C.transpose.mulVec z=0:=by rw [Matrix.mulVec_sub,xy,sub_self]
    have b0:bil (gram C) z z=0:=by rw [hbil,gram,←Matrix.mulVec_mulVec,zC,Matrix.mulVec_zero,dotProduct_zero]
    have g:= (sp z).1;rw [diag,b0,zero_add] at g
    have nn:0≤qsize z:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    have zero:qsize z=0:=by by_contra hz;have pos:=lt_of_le_of_ne nn (Ne.symm hz);dsimp [l] at g;nlinarith [mul_pos kp pos]
    apply sub_eq_zero.mp;funext i
    have pos:(z i)^2≤qsize z:=Finset.single_le_sum (fun l (_:l∈Finset.univ)=>sq_nonneg (z l)) (Finset.mem_univ i)
    change z i=0;rw [zero] at pos;nlinarith [sq_nonneg (z i)]
  have iv:=C.transpose.nonsing_inv_mul (C.transpose.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj))
  let B: M p:=(2:ℝ)⁻¹ • (H*C.transpose⁻¹)
  have bc:B*C.transpose=(2:ℝ)⁻¹ • H:=by dsimp [B];rw [Matrix.smul_mul,mul_assoc,iv,mul_one]
  have cb:C*B.transpose=(2:ℝ)⁻¹ • H:=by
    have h:=congrArg Matrix.transpose bc
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,sym] using h
  refine ⟨σ,C,B,sqrt_pos.mpr lp,by simpa [ss] using gramEq,?_⟩
  rw [tangent,bc,cb,←add_smul];norm_num

theorem physical_price {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(C B:M (p+1))
    {σ:ℝ}(sp:0<σ)(u:Vec (p+1))(D:ℝ→M (p+1))
    (cov:∀t,gram (D t)=gram (C+t • B)+Matrix.diagonal (fun _=>σ^2)):
    HasDerivAt (fun t=>factorBox (D t) I u)
      ((∑i,∑j,tangent C B i j*ddWord (factorBox (D 0) I) [i,j] u)/2) 0:=by
  let A':=σ⁻¹ • C;let B':=σ⁻¹ • B
  have c(t:ℝ):σ • (A'+t • B')=C+t • B:=by simp [A',B',smul_add,smul_smul,sp.ne',mul_comm σ t,mul_left_comm σ t]
  have h:=arbitrary_scale_price I hi A' B' sp u D (fun t=>by rw [c];exact cov t)
  have g(i j:Fin (p+1)):σ^2*tangent A' B' i j=tangent C B i j:=by
    simp [A',B',tangent,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sp.ne'];field_simp [sp.ne'];ring
  change HasDerivAt _ ((∑i,∑j,σ^2*tangent A' B' i j*_)/2) 0 at h
  simpa only [g] using h

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.realize_tangent
#print axioms SelfNormalized.EmpiricalPrice.physical_price
