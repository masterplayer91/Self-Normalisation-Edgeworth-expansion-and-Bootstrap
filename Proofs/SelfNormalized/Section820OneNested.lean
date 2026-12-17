import SelfNormalized.Section820OneDelete
import SelfNormalized.Section812Deletion
import SelfNormalized.Section818SliceResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811.Bridge

theorem nested_markov {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ:Measure Ω} {ξ:Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {f:Ω×Ξ→ℝ} {b ρ:ℝ} (h:Charge (μ.prod ξ) f b) (rp:0<ρ):
    μ.real {x | ρ < ξ.real {w | ρ < f (x,w)}} ≤ b / ρ^2 :=by
  let A:={z | ρ < f z}
  let g:=fun x=>ξ.real (Prod.mk x ⁻¹' A)
  have hm:MeasurableSet A:=measurableSet_lt measurable_const h.meas
  have gm:Measurable g:=(measurable_measure_prodMk_left (ν:=ξ) hm).ennreal_toReal
  have gi:Integrable g μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' gm.aestronglyMeasurable
    (ae_of_all μ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤g x from measureReal_nonneg)]
      exact measureReal_le_one)
  have eq:(∫x,g x ∂μ)=(μ.prod ξ).real A:=by
    unfold g Measure.real
    rw [Measure.prod_apply hm,integral_toReal (measurable_measure_prodMk_left (ν:=ξ) hm).aemeasurable
      (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)]
  have q:=Section811.width_markov μ (W:=g) (fun _=>measureReal_nonneg) gi rp
  rw [eq] at q
  refine q.trans ?_
  rw [show b/ρ^2=b/ρ/ρ by ring]
  exact div_le_div_of_nonneg_right ((Section811.width_markov (μ.prod ξ) h.nn h.int rp).trans
    (div_le_div_of_nonneg_right h.est rp.le)) rp.le

end OrdinaryWildThreeHalves.EvenFit.One
