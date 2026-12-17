import NativeTensorRemainders
open Real Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

private theorem residual_table (F:ℕ→ℝ→ℝ)(h:∀i<2,∀t,HasDerivAt (F i) (F (i+1) t) t):
    amplitudeResidual (F 0)=F 0 1-(F 0 0+F 1 0+F 2 0/2):=by
  unfold amplitudeResidual
  rw [curveDerivs 1 F (fun j hj=>h j (by omega)),curveDerivs 2 F h]

/-- Identify the Taylor table of the genuine Gaussian-smoothed acceptance
functional with the composition of three scalar remainder operators. -/
theorem physical_tensor_identity {f:E→ℝ}(sf:ContDiff ℝ 10 f)(o a b c:E):
    threeRem (physicalJet f o a b c)=amplitudeResidual (fun x=>amplitudeResidual (fun y=>
       amplitudeResidual (fun z=>f (axisPoint o a b c x y z)))):=by
  let D:=physicalJet f o a b c
  let T:=thirdVariableRem D
  let S:=yRem T
  have dx(i j:ℕ)(ij:i+j≤6)(x y:ℝ):HasDerivAt (fun z=>T i j z y) (T (i+1) j x y) x:=by
    exact (physical_derivatives sf o a b c i j 0 (by omega) x y 1).1.sub
      (((physical_derivatives sf o a b c i j 0 (by omega) x y 0).1.add
      (physical_derivatives sf o a b c i j 1 (by omega) x y 0).1).add
      ((physical_derivatives sf o a b c i j 2 (by omega) x y 0).1.div_const 2))
  have dy(i j:ℕ)(ij:i+j≤6)(x y:ℝ):HasDerivAt (T i j x) (T i (j+1) x y) y:=by
    exact (physical_derivatives sf o a b c i j 0 (by omega) x y 1).2.1.sub
      (((physical_derivatives sf o a b c i j 0 (by omega) x y 0).2.1.add
      (physical_derivatives sf o a b c i j 1 (by omega) x y 0).2.1).add
      ((physical_derivatives sf o a b c i j 2 (by omega) x y 0).2.1.div_const 2))
  have ds(i:ℕ)(hi:i<2)(x:ℝ):HasDerivAt (S i) (S (i+1) x) x:=
    (dx i 0 (by omega) x 1).sub (((dx i 0 (by omega) x 0).add (dx i 1 (by omega) x 0)).add ((dx i 2 (by omega) x 0).div_const 2))
  have z(x y:ℝ):amplitudeResidual (fun z=>f (axisPoint o a b c x y z))=T 0 0 x y:=by
    exact residual_table (fun k=>D 0 0 k x y) (fun i hi z=>(physical_derivatives sf o a b c 0 0 i (by omega) x y z).2.2)
  have y(x:ℝ):amplitudeResidual (T 0 0 x)=S 0 x:=residual_table (fun j=>T 0 j x) (fun j hj y=>dy 0 j (by omega) x y)
  simp_rw [z,y]
  exact (residual_table S ds).symm

/-- The same identification with one omitted coordinate fixed at zero. -/
theorem physical_pair_identity {f:E→ℝ}(sf:ContDiff ℝ 10 f)(o a b:E):
    tensorRem (fun i j x y=>physicalJet f o a b 0 i j 0 x y 0)=
      amplitudeResidual (fun x=>amplitudeResidual (fun y=>f (axisPoint o a b 0 x y 0))):=by
  let D:=fun i j x y=>physicalJet f o a b 0 i j 0 x y 0
  let T:=yRem D
  have d(i:ℕ)(hi:i<2)(x:ℝ):HasDerivAt (T i) (T (i+1) x) x:=
    (physical_derivatives sf o a b 0 i 0 0 (by omega) x 1 0).1.sub
      (((physical_derivatives sf o a b 0 i 0 0 (by omega) x 0 0).1.add
      (physical_derivatives sf o a b 0 i 1 0 (by omega) x 0 0).1).add
      ((physical_derivatives sf o a b 0 i 2 0 (by omega) x 0 0).1.div_const 2))
  have y(x:ℝ):amplitudeResidual (fun y=>f (axisPoint o a b 0 x y 0))=T 0 x:=by
    exact residual_table (fun j=>D 0 j x) (fun j hj y=>(physical_derivatives sf o a b 0 0 j 0 (by omega) x y 0).2.1)
  simp_rw [y];exact (residual_table T d).symm
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.physical_tensor_identity
