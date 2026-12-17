import NativeCalibratedSigned
import NativeAffineProbability
open MeasureTheory Real Set Filter
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalEndpoint EmpiricalCube EmpiricalGaussian
open PolynomialBandShift (Frame)

/-- Finite Cramér window and fourth-moment version of the fitted affine
coverage expansion. Its price constant and smallness threshold are common
to all bounded population laws and all levels in the central interval. -/
theorem native_calibrated_affine (p q:ℕ)(F:Frame (p+1) q 3){κ K η b ρ D:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0<D)(flag:Bool):
    affineParentProgram F κ K η b ρ D flag:=by
  obtain ⟨G,C,δ,gp,cp,δp,use⟩:=native_calibrated_signed p flag (U:=1+D) kp Kp ep eu bp r0 r1 (by positivity)
  refine ⟨G,8*C,δ/8,gp,by positivity,by positivity,?_⟩
  filter_upwards [use] with n rate
  intro _ M P mp std mom sp band supp small a level
  let X:=capRow (p:=p+1) (D*sqrt n)
  let μ:Measure (Vec (p+1)):=P
  let h:=(sqrt (n:ℝ))⁻¹
  let β:=8*(1+(p+1:ℕ)*M)/(n:ℝ)
  have bet:β=8*parentPrice (p+1) n M:=by dsimp [β,parentPrice];ring
  obtain ⟨A,src⟩:=native_bounded_parent P dp.le kp F std mom sp band supp
  have sl:β≤δ:=by rw [bet];linarith only [small]
  have z:=rate P F X A src sl a level
  have lc:a+(if flag then 0 else h*biasCubic ((correl P,a),parentThird P))=levelCenter (n:=n) flag P a:=by
    cases flag
    · change a+h*biasCubic ((correl P,a),parentThird P)=a+biasCubic ((correl P,a),h • parentThird P)
      exact congrArg (a+·) (cubic_value_smul .bias (correl P,a) (parentThird P) h).symm
    · rfl
  have prob:=affine_coverage_probability (n:=n) P D a flag
  change |(transformedLaw (n:=n) μ (correctedScore μ X h (populationFace μ X a h) flag)).real
     (lowerEvent (fun _=>false) (fittedCorner flag μ X a h))-(a+if flag then 0 else h*biasCubic ((correl P,a),parentThird P))|≤C*β at z
  rw [←prob,lc,bet] at z
  exact z.trans_eq (by ring)

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.native_calibrated_affine
