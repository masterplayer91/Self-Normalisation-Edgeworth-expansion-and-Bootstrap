import FirstDefectTaylor
import SecondDefectTaylor
open Real Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open CubeTensorMoments
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

def planeJet (f:E→ℝ)(x a b:E)(i j:ℕ)(s t:ℝ):ℝ:=physicalJet f x a b 0 i j 0 s t 0
def rowPlanePath (f:E→ℝ)(x a b:E)(v:RowPlane):ℝ:=f (axisPoint x a b 0 v.1 v.2 0)

theorem plane_origin (f:E→ℝ)(sf:ContDiff ℝ 10 f)(x a b:E)(i j:ℕ)(deg:i+j≤10):
    planeJet f x a b i j 0 0 = rowCoefficient i j (rowPlanePath f x a b)*((i.factorial:ℝ)*(j.factorial:ℝ)):=by
  let D:=physicalJet f x a b 0
  have dy(s:ℝ):iteratedDeriv j (fun t=>D 0 0 0 s t 0) 0=D 0 j 0 s 0 0:=by
    rw [curveDerivs j (fun v t=>D 0 v 0 s t 0) (fun k h t=>(physical_derivatives sf x a b 0 0 k 0 (by omega) s t 0).2.1)]
  have dx:iteratedDeriv i (fun s=>D 0 j 0 s 0 0) 0=D i j 0 0 0 0:=by
    rw [curveDerivs i (fun k s=>D k j 0 s 0 0) (fun k h s=>(physical_derivatives sf x a b 0 k j 0 (by omega) s 0 0).1)]
  have fy(s:ℝ):partialY j (rowPlanePath f x a b) (s,0)=D 0 j 0 s 0 0:=dy s
  rw [rowCoefficient];simp_rw [fy];rw [dx,div_mul_cancel₀ _ (by positivity)];rfl

theorem plane_bound (f:E→ℝ)(sf:ContDiff ℝ 10 f)(x a b:E)(i j:ℕ)(deg:i+j≤10)(s t:ℝ){H:ℝ}
    (B:‖iteratedFDeriv ℝ (i+j) f (axisPoint x a b 0 s t 0)‖≤H):
    |planeJet f x a b i j s t|≤H*‖a‖^i*‖b‖^j:=by
  let w:=axisWord a b 0 i j 0
  have l:w.length=i+j:=by simp [w,axisWord]
  have h:=word_bound w (f:=f) (by rw [l];exact sf.of_le (by exact_mod_cast deg)) (axisPoint x a b 0 s t 0) (H:=H) (by rw [l];exact B)
  simpa [planeJet,physicalJet,w,axisWord,normWord,mul_assoc] using h

def onePriceRem (f:E→ℝ)(x a:E):ℝ:=
  let D:=planeJet f x a 0
  D 0 0 1 0-(D 0 0 0 0+D 1 0 0 0+D 2 0 0 0/2)-rowCoefficient 4 0 (rowPlanePath f x a 0)

def twoPriceRem (f:E→ℝ)(x a b:E):ℝ:=tensorRem (planeJet f x a b)-rowCoefficient 3 3 (rowPlanePath f x a b)

/-- The one-row residual after the actual degree-four coefficient is extracted. -/
theorem one_row_price (f:E→ℝ)(sf:ContDiff ℝ 10 f)(x a:E){H:ℝ}(hp:0≤H)
    (B:∀s∈RowBox,‖iteratedFDeriv ℝ 6 f (axisPoint x a 0 0 s 0 0)‖≤H)
    (e3:rowCoefficient 3 0 (rowPlanePath f x a 0)=0)(e5:rowCoefficient 5 0 (rowPlanePath f x a 0)=0):
    |onePriceRem f x a|≤H*‖a‖^6:=by
  let d:=fun i s=>planeJet f x a 0 i 0 s 0
  have z(i:ℕ)(le:i≤10)(zi:rowCoefficient i 0 (rowPlanePath f x a 0)=0):d i 0=0:=by
    rw [show d i 0=_ from plane_origin f sf x a 0 i 0 (by omega),zi,zero_mul]
  have h:=first_defect_taylor d (fun i hi s _=>(physical_derivatives sf x a 0 0 i 0 0 (by omega) s 0 0).1)
    (z 3 (by decide) e3) (z 5 (by decide) e5) (show 0≤H*‖a‖^6 by positivity)
    (fun s hs=>by simpa [d] using plane_bound f sf x a 0 6 0 (by decide) s 0 (B s hs))
  change |d 0 1-(d 0 0+d 1 0+d 2 0/2)-rowCoefficient 4 0 (rowPlanePath f x a 0)|≤_
  have eq:=plane_origin f sf x a 0 4 0 (by decide)
  change d 4 0=_ at eq
  norm_num [Nat.factorial] at eq
  rw [eq] at h;convert h using 3 <;> ring

/-- After extracting the actual (3,3) coefficient the remaining mixed
Frechet orders are (5,3), (4,4), (3,5). -/
theorem two_row_price (f:E→ℝ)(sf:ContDiff ℝ 10 f)(x a b:E){H:ℝ}(hp:0≤H)
    (B:∀s∈RowBox,∀t∈RowBox,‖iteratedFDeriv ℝ 8 f (axisPoint x a b 0 s t 0)‖≤H)
    (e43:rowCoefficient 4 3 (rowPlanePath f x a b)=0)(e34:rowCoefficient 3 4 (rowPlanePath f x a b)=0):
    |twoPriceRem f x a b|≤H*‖a‖^5*‖b‖^3+H*‖a‖^4*‖b‖^4+H*‖a‖^3*‖b‖^5:=by
  have zero(i j:ℕ)(le:i+j≤10)(z:rowCoefficient i j (rowPlanePath f x a b)=0):planeJet f x a b i j 0 0=0:=by rw [plane_origin _ sf _ _ _ i j le,z,zero_mul]
  have q(i j:ℕ)(eq:i+j=8)(s:ℝ)(hs:s∈RowBox)(t:ℝ)(ht:t∈RowBox):|planeJet f x a b i j s t|≤H*‖a‖^i*‖b‖^j:=
    plane_bound f sf _ _ _ i j (by omega) s t (by rw [eq];exact B s hs t ht)
  have h:=second_defect_taylor (physicalJet f x a b 0) (physical_derivative_table sf x a b 0)
    (zero 4 3 (by decide) e43) (zero 3 4 (by decide) e34) (by positivity) (by positivity) (by positivity)
    (q 5 3 (by decide)) (q 4 4 (by decide)) (q 3 5 (by decide))
  change |tensorRem (planeJet f x a b)-planeJet f x a b 3 3 0 0/36|≤_ at h
  rw [plane_origin _ sf _ _ _ 3 3 (by decide)] at h;norm_num [Nat.factorial] at h
  exact h
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.one_row_price
#print axioms SelfNormalized.EmpiricalCalibration.two_row_price
