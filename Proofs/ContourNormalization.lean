import ProjectedContour
import WickEnvelope
noncomputable section
open Complex MeasureTheory Filter
open scoped BigOperators Matrix
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder ShiftedInversion GaussianSymbols

theorem gram_bil_nonnegative {k} (A R:Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (x:Vec k) :
    0≤GaussianOrthant.bil R x x := by
  change 0 ≤ ∑ i, ∑ j,x i*(R i j*x j)
  simp only [←Finset.mul_sum]
  change 0≤dotProduct x (R.mulVec x)
  rw [←fac,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun i _=>mul_self_nonneg _

theorem loaded_real_quadratic {p k n} (P:RowLaw p) (J:Finset (Fin p)) (D:Fin k→Fin p→ℝ) (a ξ:Vec k) :
    realGaussianQuadratic P J (fun i=>(contractedSource (contour a ξ) D i).re) n =
      GaussianOrthant.bil (loadedCovariance P J D n) a a := by
  let z:=fun i=>(a i:ℂ)
  have re (i:Fin p) : (contractedSource (contour a ξ) D i).re=∑ j,a j*D j i :=by
    simp [contour,contractedSource,Complex.mul_re]
  have kr (i:Fin p): contractedSource z D i=(∑ j,a j*D j i:ℝ) :=by simp [z,contractedSource]
  have ga:=congrArg Complex.re (load_gaussian P J D n z)
  simp only [kr, Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_sum] at ga
  simp only [gaussianQuadratic,kr,←Complex.ofReal_mul,←Complex.ofReal_sum,←Complex.ofReal_natCast,Complex.ofReal_re,z] at ga
  simp only [re,realGaussianQuadratic,GaussianOrthant.bil]
  convert ga using 1

  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,mul_assoc]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

theorem loaded_normalizing_factors {p k n} (P:RowLaw p) (J:Finset (Fin p)) (D:Fin k→Fin p→ℝ)
    (A:Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=loadedCovariance P J D n) (a ξ:Vec k) :
    let b:=contractedSource (contour a ξ) D
    let H:=Real.exp (GaussianOrthant.bil (loadedCovariance P J D n) a a/2)
    let factor:=Complex.exp (gaussianQuadratic P J b n/2)
    ‖factor‖ * realTiltFactor (n:=n) P J b=H ∧ ‖factor‖ ≤ H :=by
  intro b H factor
  constructor
  · unfold factor H realTiltFactor
    rw [Complex.norm_exp,Complex.div_ofNat_re,←Real.exp_add,←loaded_real_quadratic P J D a ξ]
    congr 1;ring
  · have f:factor=symbolGen A (contour a ξ):=by rw [gram_symbol _ _ fac,←load_gaussian]
    rw [f];change ‖Complex.exp ((∑j,(whiteZ A a ξ j)^2)/2)‖≤H
    rw [white_gaussian_modulus _ _ fac]
    have d:Real.exp (-GaussianOrthant.bil (loadedCovariance P J D n) ξ ξ/2)≤1:=
      Real.exp_le_one_iff.mpr (by linarith [gram_bil_nonnegative _ _ fac ξ])
    exact (mul_le_mul_of_nonneg_left d (Real.exp_pos _).le).trans_eq (mul_one _)
end SelfNormalized.CutProjection
