import SelfNormalized.Section818RankResult
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t : ℝ}

/-- A one-sided deficit at the realized parent rank. The target b is used
directly, without the upward jump in the CDF at its population quantile. -/
def shortfall (b : ℝ) (x : Ω) := max 0 (b - strict ξ f G x)

def cutShort (b : ℝ) (x : Ω) :=
  max 0 (b - ξ.real {w | G x w < rankCut μ f b})

theorem shortfall_observed {b : ℝ} {x : Ω} (bx : b ≤ position μ f x) :
    shortfall ξ f G b x ≤ max 0 (position μ f x - strict ξ f G x) :=
  max_le_max le_rfl (sub_le_sub_right bx _)

theorem shortfall_cut {b : ℝ} {x : Ω} (low : ∀ y, -1 ≤ f y)
    (bp : 0 < b) (bx : b ≤ position μ f x) :
    shortfall ξ f G b x ≤ cutShort μ ξ f G b x := by
  have q := rankCut_le μ f low bp bx
  exact max_le_max le_rfl (sub_le_sub_left (measureReal_mono
    (s₂:={w|G x w < f x}) (fun _ hw=>lt_of_lt_of_le hw q)) _)

theorem cutShort_delta (fm : Measurable f) (bounded : ∀ y, f y ≤ 1)
    {b : ℝ} (bu : b ≤ 1) (x : Ω) :
    cutShort μ ξ f G b x ≤ max 0 (deltaAt μ ξ f G (rankCut μ f b) x) :=
  max_le_max le_rfl (sub_le_sub_right (rankCut_hit μ f fm bounded bu) _)

/- Weak refit probabilities suffice at a deterministic cutoff, up to the
mass of its tie. There is no price for a population atom. -/
omit [IsProbabilityMeasure μ] in
theorem cutShort_tie (b : ℝ) (x : Ω) :
    let u := rankCut μ f b
    cutShort μ ξ f G b x ≤ max 0 (b - ξ.real {w | G x w ≤ u}) + ξ.real {w | G x w = u} := by
  intro u
  have sub : {w | G x w ≤ u} ⊆ {w | G x w < u} ∪ {w | G x w = u} :=
    fun w h=> show (G x w < u ∨ G x w = u) from lt_or_eq_of_le (show G x w ≤ u from h)
  have w := (measureReal_mono (μ:=ξ) sub).trans (measureReal_union_le ..)
  apply max_le
  · exact add_nonneg (le_max_left ..) measureReal_nonneg
  change b-ξ.real {w | G x w < u} ≤ _
  linarith only [w,le_max_right 0 (b - ξ.real {w | G x w ≤ u})]

theorem shortfall_sq_int (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (b : ℝ) : Integrable (fun x=> shortfall ξ f G b x ^ 2) μ := by
  have sm : Measurable (strict ξ f G) := (measurable_measure_prodMk_left (ν:=ξ)
    (measurableSet_lt gm (fm.comp measurable_fst))).ennreal_toReal
  refine (integrable_const ((|b|+1)^2)).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold shortfall;fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (le_max_left ..)
  exact max_le (by positivity) ((sub_le_self _ measureReal_nonneg).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

def shortTest (E T' : Set Ω) (a r L t : ℝ) :=
  (∫ x in E ∩ T',shortfall ξ f G (a+t) x^2 ∂μ) ≤ L*r^2*t

theorem short_price (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (tp : 0 < t) {S E T' : Set Ω} (sm : MeasurableSet S) (em : MeasurableSet E)
    (se : S ⊆ E) (tm : MeasurableSet T')
    (pass : ∀ x ∈ S ∩ T', strict ξ f G x ≤ a)
    (bound : shortTest μ ξ f G E T' a r L t) :
    μ.real (S ∩ T') ≤ L*r^2/t := by
  have cmp : (∫ x, (S ∩ T').indicator (fun _=>t^2) x ∂μ) ≤
      ∫ x, (E ∩ T').indicator (fun x=>shortfall ξ f G (a+t) x ^ 2) x ∂μ := by
    apply integral_mono ((integrable_const _).indicator (sm.inter tm))
      ((shortfall_sq_int μ ξ f G fm gm (a+t)).indicator (em.inter tm))
    intro x
    by_cases hx : x ∈ S ∩ T'
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ E ∩ T' from ⟨se hx.1,hx.2⟩)]
      exact pow_le_pow_left₀ tp.le ((show t≤a+t-strict ξ f G x by linarith [pass x hx]).trans
        (le_max_right ..)) 2
    · rw [indicator_of_not_mem hx]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  rw [integral_indicator (sm.inter tm),integral_indicator (em.inter tm),setIntegral_const,smul_eq_mul] at cmp
  rw [le_div_iff₀ tp]
  apply le_of_mul_le_mul_right _ tp
  rw [mul_assoc,←sq]
  exact cmp.trans bound

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
