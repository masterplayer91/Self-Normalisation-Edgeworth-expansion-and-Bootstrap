import ParentAffineTarget
import ObservedCubicSpecialization
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalEndpoint EmpiricalCube EmpiricalReservoir EmpiricalGaussian
open PolynomialBandShift (Frame)
open OperatorCylinder (qsize)

/-- The tested affine probability is exactly the pushforward sum law on the
closed lower orthant, coordinate by coordinate, including threshold ties. -/
theorem affine_coverage_probability {p n:ℕ}(P:RowLaw p)(D a:ℝ)(flag:Bool):
    let μ:Measure (Vec p):=P;let X:=capRow (p:=p) (D*sqrt n);let h:=(sqrt (n:ℝ))⁻¹
    affineCoverage (n:=n) flag P D a=(transformedLaw (n:=n) μ (correctedScore μ X h (populationFace μ X a h) flag)).real
      (lowerEvent (fun _=>false) (fittedCorner flag μ X a h)):=by
  intro μ X h
  let Y:=correctedScore μ X h (populationFace μ X a h) flag
  have ymeas:Measurable Y:=by
    change Measurable (correctedScore μ X h (populationFace μ X a h) flag)
    rw [←physical_corrected_score]
    apply cubic_affine_meas
    exact measurable_capRow _
  let f:=normalizedSum (n:=n) Y
  let E:=lowerEvent (fun _=>false) (fittedCorner flag μ X a h)
  have pre:f ⁻¹' E={w:Rows n p|∀j,h*(∑i,fittedScore flag μ X a h (w i) j)≤fittedCorner flag μ X a h j}:=by
    ext w;change (∀j,if false then _ else _) ↔ _
    simp only [Bool.false_eq_true,if_false]
    apply forall_congr';intro j
    change (∑i,Y (w i) j)/sqrt n≤_ ↔ _
    rw [div_eq_inv_mul];rfl
  change _=((Measure.pi (fun _:Fin n=>μ)).map f).real E
  rw [Measure.real,Measure.map_apply (normalizedSum_measurable Y ymeas) (lower_event_meas ..),pre]
  rfl

theorem affine_level_identity {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}(P:RowLaw p)(μ:Measure Ω)(X:Ω→Vec p)(a:ℝ)(flag:Bool)
    (sec:secondRow μ X=correl P)(third:thirdRow μ X=parentThird P):
    let h:=(sqrt (n:ℝ))⁻¹
    a+(if flag then 0 else h*biasCubic ((secondRow μ X,a),thirdRow μ X))=levelCenter (n:=n) flag P a:=by
  intro h;rw [sec,third];cases flag
  · have sh:=cubic_value_smul .bias (correl P,a) (parentThird P) h
    change a+h*biasCubic ((correl P,a),parentThird P)=a+biasCubic ((correl P,a),h • parentThird P)
    exact congrArg (a+·) sh.symm
  · rfl

theorem enlarge_spectrum {p:ℕ}(R:Matrix (Fin p) (Fin p) ℝ){k K l L:ℝ}
    (h:spectrum R k K)(lo:l≤k)(hi:K≤L):spectrum R l L:=by
  intro v
  have q:0≤qsize v:=sum_nonneg (fun _ _=>sq_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right lo q).trans (h v).1,(h v).2.trans (mul_le_mul_of_nonneg_right hi q)⟩

theorem enlarge_spectral_class {p:ℕ}(u:Entries p×ℝ){k K l L η B:ℝ}
    (s:u∈spectralClass p k K η B)(lo:l≤k)(hi:K≤L):u∈spectralClass p l L η B:=
  ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,enlarge_spectrum _ s.2.2.2.2 lo hi⟩
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.affine_coverage_probability
#print axioms SelfNormalized.EmpiricalPrice.affine_level_identity
