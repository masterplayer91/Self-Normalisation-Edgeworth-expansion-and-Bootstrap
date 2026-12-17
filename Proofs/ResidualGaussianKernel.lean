import PackedTrueReferenceGerm
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference ProjectedSandwich
open PolynomialBandShift (Frame)
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

theorem diagonal_affine_factor {p:ℕ}(A H:Mat p)(iv:H*(A*A.transpose)=1)(d v:Vec p)(dz:∀i,d i≠0)
    (U:Set (Vec p))(mu:MeasurableSet U):
    (factorLaw A).real ((fun x=>fun i=>d i*x i+v i)⁻¹' U)=
      ∫y in U,gaussianKernel (fun i j=>(d i)⁻¹*H i j*(d j)⁻¹) v y:=by
  let D:Mat p:=diagonal d
  let E:Mat p:=diagonal (fun i=>(d i)⁻¹)
  have left:E*D=1:=by
    unfold E D;rw [diagonal_mul_diagonal]
    ext i j
    by_cases e:i=j
    · subst j;simp [dz i]
    · simp [diagonal_apply,Matrix.one_apply,e]
  have me:(fun i j=>(d i)⁻¹*H i j*(d j)⁻¹)=E*H*E:=by
    funext i j;simp [E,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have cert:(E*H*E)*((D*A)*(D*A).transpose)=1:=by
    have tr:D.transpose=D:= by simp [D]
    rw [Matrix.transpose_mul,tr]
    calc
      _=E*(H*((E*D)*(A*A.transpose)))*D:=by simp only [Matrix.mul_assoc]
      _=1:=by rw [left,Matrix.one_mul,iv,Matrix.mul_one,left]
  rw [me,←gaussian_kernel_region (D*A) (E*H*E) cert v U mu,←factorLaw_boundary]
  · unfold factorLaw
    have mA:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
    have mB:Measurable (D*A).mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
    rw [map_measureReal_apply mA (mu.preimage (measurable_pi_lambda _ (fun i=>(measurable_const.mul (measurable_pi_apply i)).add measurable_const))),
      map_measureReal_apply mB (mu.preimage (by fun_prop))]
    congr 1
    ext x
    change (fun i=>d i*(A.mulVec x i)+v i)∈U ↔ (D*A).mulVec x+v∈U
    rw [←Matrix.mulVec_mulVec]
    have e:D.mulVec (A.mulVec x)+v=(fun i=>d i*(A.mulVec x i)+v i):=by
      funext i;change ((diagonal d).mulVec (A.mulVec x)) i+v i=_;rw [Matrix.mulVec_diagonal]
    rw [e]
  · exact mu.preimage (by fun_prop)

def retainedNum {p m:ℕ}(v:Fin m→RawRow p)(u:Fin m→ℝ)(sv:ℝ)(x:Vec p):Vec p:=
  fun i=>sv*x i+∑l,u l*(v l).1 i

/-- The full residual Gaussian after deleting m rows has covariance
(1−m z)R. The retained numerator is translated before division by the
empirical raw standard deviation. This formula applies on every measurable
event, including events with fitted, data-dependent widths. -/
theorem residual_gaussian_formula {p m:ℕ}(A H:Mat p)(iv:H*(A*A.transpose)=1)(z:ℝ)(om:0<1-(m:ℝ)*z)
    (S:Axes p)(pos:∀i,0<S.2.1 i i)(r:Fin m→RawRow p)(u:Fin m→ℝ)(U:Set (Vec p))(mu:MeasurableSet U):
    (factorLaw A).real ((fun x=>fun i=>retainedNum r u (sqrt (1-(m:ℝ)*z)) x i / sqrt (S.2.1 i i))⁻¹' U)=
      ∫y in U,gaussianKernel (manyPrecision (m:=m) z H S) (manyMean S r u) y:=by
  let sv:=sqrt (1-(m:ℝ)*z)
  let sd:=fun i=>sqrt (S.2.1 i i)
  let d:=fun i=>sv/sd i
  have sh:0<sv:=sqrt_pos.2 om
  have sj(i):0<sd i:=sqrt_pos.2 (pos i)
  have iz:∀i,d i≠0:=fun i=>div_ne_zero sh.ne' (sj i).ne'
  have eq:(fun x=>fun i=>retainedNum r u (sqrt (1-(m:ℝ)*z)) x i / sqrt (S.2.1 i i))=
      (fun x=>fun i=>d i*x i+manyMean S r u i):=by
    funext x i;dsimp [retainedNum,d,sv,sd,manyMean];ring
  have pe:(fun i j=>(d i)⁻¹*H i j*(d j)⁻¹)=manyPrecision (m:=m) z H S:=by
    funext i j
    change (sv/sd i)⁻¹*H i j*(sv/sd j)⁻¹=sd i*H i j*sd j/(1-(m:ℝ)*z)
    have sq:sv^2=1-(m:ℝ)*z:=sq_sqrt om.le
    rw [←sq];simp only [inv_div];field_simp;exact Or.inl (pow_two _)
  rw [eq,←pe];exact diagonal_affine_factor A H iv d _ iz U mu
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.residual_gaussian_formula
