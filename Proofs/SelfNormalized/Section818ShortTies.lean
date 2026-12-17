import SelfNormalized.Section818ShortResult
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t : ℝ}


def weakGap (b : ℝ) (x : Ω) :=
  max 0 (b - ξ.real {w | G x w ≤ rankCut μ f b})

def tieAt (b : ℝ) (x : Ω) :=
  if f x = rankCut μ f b then ξ.real {w | G x w = rankCut μ f b} else 0

/-- The refit tie is only charged where the realized parent lands on the
deterministic cutoff itself. Neither law needs to be diffuse. -/
theorem shortfall_weak {b : ℝ} {x : Ω} (low : ∀ y, -1 ≤ f y)
    (bp : 0 < b) (bx : b ≤ position μ f x) :
    shortfall ξ f G b x ≤ weakGap μ ξ f G b x + tieAt μ ξ f G b x := by
  unfold tieAt
  split_ifs with h
  · exact (shortfall_cut μ ξ f G low bp bx).trans (cutShort_tie μ ξ f G b x)
  have q := lt_of_le_of_ne (rankCut_le μ f low bp bx) (Ne.symm h)
  rw [add_zero]
  exact max_le_max le_rfl (sub_le_sub_left (measureReal_mono
    (s₂:={w|G x w < f x}) (fun _ hw=>lt_of_le_of_lt hw q)) _)

theorem shortTest_weak (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    {E U : Set Ω} (low : ∀ y, -1 ≤ f y) (bp : 0 < a+t)
    (hu : ∀ x ∈ U, a+t ≤ position μ f x)
    (hm : MeasurableSet (E ∩ U))
    (gw : IntegrableOn (fun x=>weakGap μ ξ f G (a+t) x ^ 2) (E ∩ U) μ)
    (gt : IntegrableOn (fun x=>tieAt μ ξ f G (a+t) x ^ 2) (E ∩ U) μ)
    (bound : 2 * ((∫ x in E ∩ U, weakGap μ ξ f G (a+t) x ^2 ∂μ) +
      (∫ x in E ∩ U, tieAt μ ξ f G (a+t) x ^2 ∂μ)) ≤ L*r^2*t) :
    shortTest μ ξ f G E U a r L t := by
  rw [←integral_add gw gt, ←integral_const_mul] at bound
  refine le_trans ?_ bound
  apply setIntegral_mono_on (shortfall_sq_int μ ξ f G fm gm _).integrableOn
    ((gw.add gt).const_mul 2) hm
  intro x hx
  have c := shortfall_weak μ ξ f G low bp (hu x hx.2)
  have d := pow_le_pow_left₀ (show 0 ≤ shortfall ξ f G (a+t) x from le_max_left ..) c 2
  change _ ≤ 2 * (weakGap μ ξ f G (a+t) x ^2 + tieAt μ ξ f G (a+t) x ^2)
  nlinarith only [d,sq_nonneg (weakGap μ ξ f G (a+t) x - tieAt μ ξ f G (a+t) x)]

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
