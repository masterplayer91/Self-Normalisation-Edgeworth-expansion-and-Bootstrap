import SelfNormalized.Section818ShortTies
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) {b c : ℝ}

/-- Include all observations below the cutoff and exactly the fraction
of ties that brings the included population mass to b. -/
def fill (b : ℝ) (x : Ω) :=
  {y | f y < rankCut μ f b}.indicator (fun _ => (1:ℝ)) x +
  {y | f y = rankCut μ f b}.indicator
    (fun _ => (b - μ.real {y | f y < rankCut μ f b}) / μ.real {y | f y = rankCut μ f b}) x

omit [IsProbabilityMeasure μ] in
theorem fill_below (x : Ω) (h : f x < rankCut μ f b) : fill μ f b x = 1 := by
  simp [fill,Set.indicator,h,h.ne]

omit [IsProbabilityMeasure μ] in
theorem fill_above (x : Ω) (h : rankCut μ f b < f x) : fill μ f b x = 0 := by
  simp [fill,Set.indicator,h.le,h.ne']

omit [IsProbabilityMeasure μ] in
theorem fill_tie (x : Ω) (h : f x = rankCut μ f b) : fill μ f b x =
    (b - μ.real {y | f y < rankCut μ f b}) / μ.real {y | f y = rankCut μ f b} := by
  simp [fill,Set.indicator,h]

theorem fill_int (fm : Measurable f) (b : ℝ) : Integrable (fill μ f b) μ := by
  unfold fill
  exact ((integrable_const _).indicator (measurableSet_lt fm measurable_const)).add
    ((integrable_const _).indicator (measurableSet_eq_fun fm measurable_const))

theorem fill_bounds (fm : Measurable f) (low : ∀ x,-1 ≤ f x) (high : ∀ x,f x ≤ 1)
    (bp : 0 < b) (bu : b ≤ 1) :
    0 ≤ b - μ.real {y | f y < rankCut μ f b} ∧
    b - μ.real {y | f y < rankCut μ f b} ≤ μ.real {y | f y = rankCut μ f b} := by
  constructor
  · apply sub_nonneg.mpr
    refine le_trans (measureReal_mono ?_) (position_bound μ f high bp.le)
    intro x hx
    exact le_of_not_gt fun h => (not_le_of_gt hx) (rankCut_le μ f low bp h.le)
  · rw [sub_le_iff_le_add']
    have sub : {x | f x ≤ rankCut μ f b} ⊆
        {x | f x < rankCut μ f b} ∪ {x | f x = rankCut μ f b} :=
      fun x hx=> show f x < rankCut μ f b ∨ f x = rankCut μ f b from
        lt_or_eq_of_le (show f x ≤ rankCut μ f b from hx)
    exact (rankCut_hit μ f fm high bu).trans
      ((measureReal_mono sub).trans (measureReal_union_le ..))

theorem fill_mean (fm : Measurable f) (low : ∀ x,-1 ≤ f x) (high : ∀ x,f x ≤ 1)
    (bp : 0 < b) (bu : b ≤ 1) :
    ∫ x, fill μ f b x ∂μ = b := by
  have ml : MeasurableSet {x | f x < rankCut μ f b} := measurableSet_lt fm measurable_const
  have me : MeasurableSet {x | f x = rankCut μ f b} := measurableSet_eq_fun fm measurable_const
  obtain ⟨l,g⟩ := fill_bounds μ f fm low high bp bu
  unfold fill
  rw [integral_add ((integrable_const _).indicator ml) ((integrable_const _).indicator me),
    integral_indicator ml, integral_indicator me, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul,mul_one]
  by_cases h : μ.real {x | f x = rankCut μ f b} = 0
  · rw [h,zero_mul,add_zero]
    linarith
  · rw [mul_div_cancel₀ _ h]
    ring

theorem fill_mem (fm : Measurable f) (low : ∀ x,-1 ≤ f x) (high : ∀ x,f x ≤ 1)
    (bp : 0 < b) (bu : b ≤ 1) (x : Ω) : fill μ f b x ∈ Icc (0:ℝ) 1 := by
  rcases lt_trichotomy (f x) (rankCut μ f b) with l|e|g
  · rw [fill_below μ f x l];exact ⟨zero_le_one,le_rfl⟩
  · rw [fill_tie μ f x e]
    obtain ⟨l,g⟩ := fill_bounds μ f fm low high bp bu
    refine ⟨div_nonneg l measureReal_nonneg,?_⟩
    rcases (measureReal_nonneg (μ:=μ) (s:={x|f x=rankCut μ f b})).eq_or_lt with h|h
    · rw [←h,div_zero];exact zero_le_one
    · exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact g)
  · rw [fill_above μ f x g];exact ⟨le_rfl,zero_le_one⟩

theorem fill_mono (fm : Measurable f) (low : ∀ x,-1 ≤ f x) (high : ∀ x,f x ≤ 1)
    (bp : 0 < b) (cu : c ≤ 1) (bc : b ≤ c) (x : Ω) : fill μ f b x ≤ fill μ f c x := by
  have lower := (fill_mem μ f fm low high (bp.trans_le bc) cu x).1
  have upper := (fill_mem μ f fm low high bp (bc.trans cu) x).2
  have q : rankCut μ f b ≤ rankCut μ f c := by
    refine csInf_le ⟨-1,?_⟩ (bc.trans (rankCut_hit μ f fm high cu))
    intro v hv
    by_contra! lt
    have em : {y | f y ≤ v} = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun y hy => (not_le_of_gt lt) ((low y).trans hy)
    change b ≤ μ.real {y | f y ≤ v} at hv
    rw [em,measureReal_empty] at hv
    exact (not_le_of_gt bp) hv
  by_cases u : f x < rankCut μ f c
  · rw [fill_below μ f x u]; exact upper
  by_cases l : rankCut μ f b < f x
  · rw [fill_above μ f x l]; exact lower
  have t : f x = rankCut μ f b := le_antisymm (le_of_not_gt l) (q.trans (le_of_not_gt u))
  have v : f x = rankCut μ f c := le_antisymm (t.le.trans q) (le_of_not_gt u)
  rw [fill_tie μ f x t,fill_tie μ f x v,←t,←v]
  exact div_le_div_of_nonneg_right (sub_le_sub_right bc _) measureReal_nonneg

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
