import ResidualGaussianKernel
import PackedGaussianMajority
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference ProjectedSandwich BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 500000
set_option maxRecDepth 1800

theorem factor_scale {p:ℕ}(A:Mat p)(c:ℝ):
    factorLaw (c • A)=(factorLaw A).map (fun w=>c • w):=by
  unfold factorLaw
  rw [Measure.map_map (by fun_prop) (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)]
  congr 1;funext w;exact Matrix.smul_mulVec_assoc _ _ _

/-- Delete m independent reference rows at the original sampling amplitude.
The remainder is a Gaussian numerator and a deterministic degree-two anchor. -/
theorem projected_deletion_measure {p k:ℕ}(F:Frame p k 4)(A:Mat p)(m t:ℕ)(h:ℝ)(hp:0<h)
    (tp:0<t)(full:((t:ℝ)+m)*h^2=1)(v:EV k)(U:Set (EV k))(mu:MeasurableSet U)(d:EV k):
    ((step (projectedNormal F h A (h^2 • v)))^[t] (indicatorTest U mu)).value d=
      (factorLaw A).real {w|d+(lowPut F (sqrt (1-(m:ℝ)*h^2) • w)+(1-(m:ℝ)*h^2) • v)∈U}:=by
  let sc:=sqrt (t:ℝ)
  let z:=sc⁻¹
  let c:=sc*h
  have tp':0<(t:ℝ):=by exact_mod_cast tp
  have sp:0<sc:=sqrt_pos.2 tp'
  have eq:(t:ℝ)*z^2=1:=by dsimp [z,sc];rw [inv_pow,sq_sqrt tp'.le,mul_inv_cancel₀ tp'.ne']
  have ec:z*c=h:=by dsimp [z,c];field_simp
  have c0:0≤c:=(mul_pos sp hp).le
  have ss:(t:ℝ)*h^2=1-(m:ℝ)*h^2:=by linarith only [full]
  have root:sqrt (1-(m:ℝ)*h^2)=c:=by
    have e:c^2=1-(m:ℝ)*h^2:=by dsimp [c,sc];rw [mul_pow,sq_sqrt tp'.le,ss]
    rw [←e,sqrt_sq c0]
  have ve:t • (h^2 • v)=(1-(m:ℝ)*h^2) • v:=by
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,ss]
  have q(P Q:Measure (EV k))[IsProbabilityMeasure P][IsProbabilityMeasure Q](e:P=Q):
      ((step P)^[t] (indicatorTest U mu)).value d=((step Q)^[t] (indicatorTest U mu)).value d:=by subst Q;rfl
  rw [←q _ _ (projectedNormal_rescale F A z c h (h^2 • v) ec),packed_normal_exact F t z eq (c • A) _ U mu d,
    factor_scale, map_measureReal_apply (show Measurable (fun w:Vec p=>c • w) by fun_prop),ve,root]
  · rfl
  · exact mu.preimage (by fun_prop)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.projected_deletion_measure
