import SelfNormalized.Section819MaskDirection
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

theorem mask_response (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (S:Finset (Fin p)) (t:ℝ) (m:ℕ) (X:Table p):
    |responseSlope P A S t m X-responseSlope P A Finset.univ t m X| ≤
      ∑J:Finset (Fin p), |layerSlope P A S t J X-layerSlope P A Finset.univ t J X|:=by
  let f:=fun J=> |layerSlope P A S t J X-layerSlope P A Finset.univ t J X|
  simp only [responseSlope,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    ←sum_sub_distrib,←mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have a: (∑i∈range m, ∑J∈(univ:Finset (Fin p)).powersetCard i,f J)≤∑J,f J:=by
    have eq(i:ℕ):(univ:Finset (Fin p)).powersetCard i=
        (univ:Finset (Finset (Fin p))).filter (fun J=>J.card=i):=by ext J;simp
    simp_rw [eq];rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>abs_nonneg _)
  apply le_trans _ a
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact abs_sum_le_sum_abs ..

end OrdinaryWildThreeHalves.EvenFit
