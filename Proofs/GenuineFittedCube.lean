import FittedCubeWindow
import FourthFitRegular
import RawCubeFiniteWindow
import EmpiricalScaleEquivariance
open MeasureTheory Real Set Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT EmpiricalGaussian

theorem genuine_fitted_trial {p k:ℕ}[NeZero p](F:Frame p k 2){M b ρ κ Λ:ℝ}(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(kp:0<κ):
    ∃G c u D:ℝ,0<G ∧ 0<c ∧ 0≤u ∧ u<1 ∧ 0<D ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),
    standardRows P→momentBound P 4 M→spectralBounds P κ Λ→
    (∀t∈band b (G*maxFreq n p),‖∫z,phase F t z ∂(P:Measure (Vec p))‖≤ρ)→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D/n ∧ ∀x:Rows n p,x∉Z →
    ‖fittedMean x‖≤1 ∧ (∀j,1/4 ≤ inSample x j j) ∧ (∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2) ∧
    spectralBounds (standardizedFitted x (varianceScale x)) (κ/2) (Λ+κ/2) ∧
    RawTrialModel (n:=n) (indexLaw n) (cubeRows x) (cubeRadius x) (sampleFactor x) F
      5 (2*(1+p)) 1 c u (κ/2) (Λ+κ/2) (cubePrice x):=by
  obtain ⟨D,dp,raw⟩:=fit_four_regular (p:=p) (Λ:=Λ) mp kp
  obtain ⟨G,c,u,H,gp,cp,u0,u1,hp,win⟩:=primitive_fitted_window F mp bp r0 r1
  refine ⟨G,c,u,D+H,gp,cp,u0,u1,add_pos dp hp,?_⟩
  intro n _ P std mom spec gap
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨S,sp,gs⟩:=raw n P std mom spec
  obtain ⟨Z,zp,gz⟩:=win n P mom gap
  refine ⟨S∪Z,(measureReal_union_le ..).trans ((add_le_add sp zp).trans_eq (add_div ..).symm),?_⟩
  intro x hx
  obtain ⟨avg,floor,scale,scatter,mx⟩:=gs x (fun g=>hx (Or.inl g))
  refine ⟨avg,floor,scale,scatter,fitted_cube_trial x F (half_pos kp) avg
    (fun j=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (floor j)) scale scatter mx (gz x (fun g=>hx (Or.inr g)) avg scale)⟩

theorem fitted_cube_index_cdf {p n:ℕ}[NeZero n][NeZero p](x:Rows n p)(dp:∀j,0<varianceScale x j)(t:ℝ):
    (Measure.pi (fun _:Fin n=>indexLaw n)).real {z|maximum .absolute (fun i=>cubeRows x (z i))≤t}=
    (Measure.pi (fun _:Fin n=>fitted x)).real {z|maximum .absolute z≤t}:=by
  let fn:=fun σ:Fin n→Fin n=>fun i=>centered x (σ i)
  have mf:MeasurePreserving fn (Measure.pi (fun _:Fin n=>indexLaw n)) (Measure.pi (fun _:Fin n=>fitted x)):=by
    apply measurePreserving_pi;intro i;exact ⟨measurable_of_finite _,rfl⟩
  let S:={z:Rows n p|maximum .absolute z≤t}
  have ms:MeasurableSet S:=measurableSet_le (EmpiricalRankEvents.maximum_measurable (n:=n) (p:=p) .absolute) measurable_const
  have eq(σ:Fin n→Fin n):maximum .absolute (fun i=>cubeRows x (σ i))=maximum .absolute (fn σ):=
    scaled_maximum (varianceScale x) dp .absolute (fn σ)
  have seteq:{z:Fin n→Fin n|maximum .absolute (fun i=>cubeRows x (z i))≤t}=fn ⁻¹' S:=by ext z;change _ ≤ t ↔ _ ≤ t;rw [eq]
  rw [seteq];exact congrArg ENNReal.toReal (mf.measure_preimage ms.nullMeasurableSet)

theorem genuine_fitted_cube_cdf {p k:ℕ}[NeZero p](F:Frame p k 2){M b ρ κ Λ T:ℝ}
    (mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(kp:0<κ)(tp:0≤T):
    ∃G D H:ℝ,0<G ∧ 0<D ∧ 0<H ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p),
    standardRows P→momentBound P 4 M→spectralBounds P κ Λ→
    (∀t∈band b (G*maxFreq n p),‖∫z,phase F t z ∂(P:Measure (Vec p))‖≤ρ)→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D/n ∧ ∀x:Rows n p,x∉Z →
    ‖fittedMean x‖≤1 ∧ (∀j,1/4 ≤ inSample x j j) ∧ (∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2) ∧
    spectralBounds (standardizedFitted x (varianceScale x)) (κ/2) (Λ+κ/2) ∧
    ∀t∈Icc 0 T,|(Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .absolute y≤t}-
        diagonalCdf (sampleFactor x) true t|≤H*cubePrice x:=by
  obtain ⟨G,c,u,D,gp,cp,u0,u1,dp,fit⟩:=genuine_fitted_trial (Λ:=Λ) F mp bp r0 r1 kp
  obtain ⟨H,hp,trial⟩:=finite_window_raw_cube p (K:=Λ+κ/2) (by norm_num:(0:ℝ)≤5)
    (by positivity:(0:ℝ)≤2*(1+(p:ℝ))) zero_le_one tp cp u0 u1 (half_pos kp)
  refine ⟨G,D,H,gp,dp,hp,?_⟩
  filter_upwards [trial] with n ce
  intro _ P std mom spec gap
  obtain ⟨Z,zp,good⟩:=fit n P std mom spec gap
  refine ⟨Z,zp,?_⟩
  intro x hx
  obtain ⟨av,dg,sc,sp,model⟩:=good x hx
  refine ⟨av,dg,sc,sp,?_⟩
  intro t tb
  have d:=ce (indexLaw n) (cubeRows x) (cubeRadius x) (sampleFactor x) F model t tb
  rwa [fitted_cube_index_cdf x (fun j=>by linarith only [(sc j).1])] at d
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.genuine_fitted_cube_cdf
