import SelfNormalized.Section818RankPair
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t : ℝ}

/-- All cutoffs in this argument are deterministic quantiles of a
population rank law. No conditional inverse is needed. -/
def rankCut (b : ℝ) := sInf {u : ℝ | b ≤ μ.real {x | f x ≤ u}}

theorem rankCut_hit (fm : Measurable f) (bounded : ∀ x, f x ≤ 1)
    {b : ℝ} (bu : b ≤ 1) :
    b ≤ μ.real {x | f x ≤ rankCut μ f b} := by
  have top : {x | f x ≤ 1} = Set.univ := Set.eq_univ_of_forall bounded
  have ne : Set.Nonempty {u : ℝ | b ≤ μ.real {x | f x ≤ u}} :=
    ⟨1,by simp only [mem_setOf_eq,top,measureReal_univ_eq_one];exact bu⟩
  by_contra! gt
  obtain ⟨v,vl,vg⟩ := rank_right μ f fm gt
  apply (not_le_of_gt vl)
  apply le_csInf ne
  intro u hu
  exact le_of_not_gt fun h => (not_le_of_gt vg)
    (le_trans hu (measureReal_mono (fun _ hx => le_trans hx h.le)))

omit [IsProbabilityMeasure μ] in
theorem rankCut_le (bounded : ∀ x, -1 ≤ f x)
    {x : Ω} {b : ℝ} (bp : 0 < b) (lo : b ≤ position μ f x) :
    rankCut μ f b ≤ f x := by
  refine csInf_le ⟨-1,?_⟩ lo
  intro u hu
  by_contra! h
  have ne : {y | f y ≤ u} = ∅ :=
    Set.eq_empty_iff_forall_not_mem.mpr fun y hy => (not_le_of_gt h) ((bounded y).trans hy)
  change b ≤ μ.real {y| f y ≤ u} at hu
  rw [ne,measureReal_empty] at hu
  exact (not_le_of_gt bp) hu

def zone (a t : ℝ) :=
  {x | a+t < position μ f x ∧ position μ f x ≤ a+2*t}

theorem zone_meas (fm : Measurable f) (a t : ℝ) : MeasurableSet (zone μ f a t) :=
  (measurableSet_lt measurable_const (position_meas μ f fm)).inter
    (measurableSet_le (position_meas μ f fm) measurable_const)

def deltaAt (u : ℝ) (x : Ω) :=
  μ.real {y | f y ≤ u} - ξ.real {w | G x w < u}

omit [IsProbabilityMeasure μ] in
theorem deltaAt_meas (gm : Measurable (Function.uncurry G)) (u : ℝ) :
    Measurable (deltaAt μ ξ f G u) :=
  measurable_const.sub
    (measurable_measure_prodMk_left (ν:=ξ) (measurableSet_lt gm measurable_const)).ennreal_toReal

theorem deltaAt_abs (u : ℝ) (x : Ω) :
    |deltaAt μ ξ f G u x| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

theorem deltaAt_sq_int (gm : Measurable (Function.uncurry G)) (u : ℝ) :
    Integrable (fun x => deltaAt μ ξ f G u x ^ 2) μ := by
  refine (integrable_const (1:ℝ)).mono'
    ((deltaAt_meas μ ξ f G gm u).pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (deltaAt_abs μ ξ f G u x)

/-- The localization only involves a deterministic level u. -/
def zoneMoment (E : Set Ω) (a t : ℝ) :=
  ∫ x in E ∩ zone μ f a t, (deltaAt μ ξ f G (rankCut μ f (a+t)) x)^2 ∂μ

theorem zone_price (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (low : ∀ x, -1 ≤ f x) (high : ∀ x, f x ≤ 1)
    (an : 0 ≤ a) (tp : 0 < t) (atop : a+t ≤ 1)
    {S E : Set Ω} (sm : MeasurableSet S) (em : MeasurableSet E) (se : S ⊆ E)
    (pass : ∀ x ∈ S, a+t < position μ f x → strict ξ f G x ≤ a) :
    μ.real (S ∩ zone μ f a t)*t^2 ≤ zoneMoment μ ξ f G E a t := by
  let u := rankCut μ f (a+t)
  have zm := zone_meas μ f fm a t
  let A := E ∩ zone μ f a t
  have am : MeasurableSet A := em.inter (zone_meas μ f fm a t)
  have hit := rankCut_hit μ f fm high atop
  have far (x : Ω) (hx : x ∈ S ∩ zone μ f a t) : t ≤ deltaAt μ ξ f G u x := by
    have hp := pass x hx.1 hx.2.1
    have q : u ≤ f x := rankCut_le μ f low (by linarith) hx.2.1.le
    have inc : ξ.real {w | G x w < u} ≤ a :=
      (measureReal_mono (μ:=ξ) (s₁:={w | G x w < u}) (s₂:={w | G x w < f x})
        (fun w hw => lt_of_lt_of_le hw q)).trans hp
    unfold deltaAt u at *
    linarith only [hit,inc]
  have cmp : (∫ x, (S ∩ zone μ f a t).indicator (fun _=>t^2) x ∂μ) ≤
      ∫ x, A.indicator (fun x=>deltaAt μ ξ f G u x ^ 2) x ∂μ := by
    apply integral_mono ((integrable_const _).indicator (sm.inter zm))
      ((deltaAt_sq_int μ ξ f G gm u).indicator am)
    intro x
    by_cases hx : x ∈ S ∩ zone μ f a t
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ A from ⟨se hx.1,hx.2⟩)]
      exact pow_le_pow_left₀ tp.le (far x hx) 2
    · rw [indicator_of_not_mem hx]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  rw [integral_indicator (sm.inter zm),integral_indicator am,setIntegral_const,smul_eq_mul] at cmp
  exact cmp

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
