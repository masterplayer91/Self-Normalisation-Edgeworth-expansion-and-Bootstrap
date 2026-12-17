import CubeObservedPrice
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion
theorem measured_data_faces {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}[NeZero n][NeZero p]
    (X:Ω→V p)(m:Measurable X){a:ℝ}(ap:0<a)(au:a≤1):
    Measurable (fun z:Fin n→Ω=>fun j=>cutoff empirical .absolute (fun i=>X (z i)) a*
       sqrt (sampleRawGram (fun i=>X (z i)) j j)):=by
  let v: (Fin n→Ω)→Rows n p:=fun z i=>X (z i)
  have vm:Measurable v:=measurable_pi_lambda _ (fun i=>m.comp (measurable_pi_apply i))
  have cv:Measurable (fun z:Fin n→Ω=>cutoff empirical .absolute (v z) a):=
    (absolute_cutoff_measurable ap au).comp vm
  apply measurable_pi_lambda;intro j
  have xm(i:Fin n):Measurable (fun z:Fin n→Ω=>X (z i) j):=((measurable_pi_apply j).comp m).comp (measurable_pi_apply i)
  have vv:Measurable (fun z:Fin n→Ω=>sqrt ((n:ℝ)⁻¹*∑i,X (z i) j*X (z i) j)):=
    ((Finset.measurable_sum _ (fun i _=>(xm i).mul (xm i))).const_mul _).sqrt
  exact cv.mul vv
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.measured_data_faces
