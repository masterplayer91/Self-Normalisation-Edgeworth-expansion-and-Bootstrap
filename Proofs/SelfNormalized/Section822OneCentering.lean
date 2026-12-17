import SelfNormalized.Section822OneExpected
import SelfNormalized.Section822OneWeighted

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)

namespace Trilinear


theorem layer_expected (wt:weightClass ν B) (match3:Matches ν)
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (J:Finset (Fin p)):
    Expected (sample ν n) (fun w=>weightedLayer P A x w t J) (randomLayer P A x t J):=by
  by_cases h:J=∅
  · simp only [weightedLayer,randomLayer,if_pos h]
    exact Expected.const _
  simp only [weightedLayer,randomLayer,if_neg h,skew_identity]
  apply Expected.add (Expected.const _)
  let j:=coreIndex J
  let R:=fun i=>A (j i)
  let V:=fitDual P j R
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  let f:=fun i k l (w:Vec n)=>tensor V t E i k l*weightedMoment x w (j i) (j k) (j l)
  refine Expected.sum (f:=fun i w=>∑k,∑l,f i k l w) ?_
  intro i
  refine Expected.sum (f:=fun k w=>∑l,f i k l w) ?_
  intro k
  exact Expected.sum (f:=f i k) (fun l=>Expected.mul _ (moment_expected wt match3 x _ _ _))

theorem base_expected (wt:weightClass ν B) (match3:Matches ν)
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):
    Expected (sample ν n) (fun w=>weightedBase P A x w t) (randomBase P A x t):=by
  unfold weightedBase randomBase affinePartial
  refine Expected.sum (f:=fun i w=>(-1:ℝ)^i*affineLayer (weightedLayer P A x w t) i) ?_
  intro i
  refine Expected.mul _ ?_
  unfold affineLayer
  exact Expected.sum (f:=fun J w=>weightedLayer P A x w t J) (layer_expected wt match3 P A x t)

/-- Exact centering of the unprojected comparison, conditional on x.
Here t may be any function of x but is held fixed during resampling. -/
theorem centered_expectation (wt:weightClass ν B) (match3:Matches ν)
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):
    Expected (sample ν n) (fun w=>centeredCDF P A x w t) (fullCDF P A x t):=by
  let f:=gramResponse n P A t
  obtain ⟨hi,he,_⟩:=response_moments wt f x
  have u:Expected (sample ν n) (fun w=>f (gramNoise id x w)) 0:=⟨hi,he⟩
  have d:=(base_expected wt match3 P A x t).add ((Expected.const (f (gramDiff P x))).add u)
  rw [full_split]
  simp only [centeredCDF,map_add]
  simpa only [f,add_zero] using d

#print axioms centered_expectation

end Trilinear

end OrdinaryWildThreeHalves.EvenFit.One
