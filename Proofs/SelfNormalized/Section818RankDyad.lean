import SelfNormalized.Section818RankZone
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t : ℝ}

/-- Conditional second moments only on the rank interval of interest,
at one deterministic rank cutoff per scale. -/
def Localized (E : Set Ω) (a r L : ℝ) : Prop :=
  ∀ t : ℝ, r ≤ t → a+t ≤ 1 → zoneMoment μ ξ f G E a t ≤ L*r^2*t

theorem zone_sum (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (low : ∀ x, -1 ≤ f x) (high : ∀ x, f x ≤ 1)
    (an : 0 ≤ a) (rp : 0 < r) (ln : 0 ≤ L)
    {S E : Set Ω} (sm : MeasurableSet S) (em : MeasurableSet E) (se : S ⊆ E)
    (pass : ∀ x ∈ S, a + r < position μ f x → strict ξ f G x ≤ a)
    (bound : Localized μ ξ f G E a r L) (j : ℕ) (tr : r ≤ t)
    (top : 1 ≤ a + (2:ℝ)^j * t) :
    μ.real (S ∩ {x | a+t < position μ f x}) ≤ 2*L*r^2/t := by
  have tp := rp.trans_le tr
  have empty (t : ℝ) (t0 : 0 < t) (h : 1 ≤ a+t) :
      μ.real (S ∩ {x | a+t < position μ f x}) ≤ 2*L*r^2/t := by
    have e : S ∩ {x | a+t < position μ f x} = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun x hx =>
        (not_le_of_gt hx.2) ((show position μ f x ≤ 1 from measureReal_le_one).trans h)
    rw [e,measureReal_empty]
    positivity
  induction j generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at top
    exact empty t tp top
  | succ j ih =>
    rcases le_total 1 (a+t) with u|u
    · exact empty t tp u
    have sub : S ∩ {x | a+t < position μ f x} ⊆
        S ∩ zone μ f a t ∪ (S ∩ {x | a+2*t < position μ f x}) := by
      intro x hx
      rcases le_or_gt (position μ f x) (a+2*t) with h|h
      · exact Or.inl ⟨hx.1,hx.2,h⟩
      · exact Or.inr ⟨hx.1,h⟩
    have hl := zone_price μ ξ f G fm gm low high an tp u sm em se
      (fun x hx q => pass x hx (lt_of_le_of_lt (add_le_add le_rfl tr) q))
    have h₁ : μ.real (S ∩ zone μ f a t) ≤ L*r^2/t := by
      rw [le_div_iff₀ tp]
      apply le_of_mul_le_mul_right _ tp
      rw [mul_assoc,←sq]
      exact hl.trans (bound t tr u)
    have h₂ := ih (t:=2*t) (by linarith) (by rw [pow_succ,mul_assoc] at top;exact top)
      (by positivity)
    exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
      ((add_le_add h₁ h₂).trans_eq (by field_simp;ring))

theorem rank_local (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (low : ∀ x, -1 ≤ f x) (high : ∀ x, f x ≤ 1)
    (an : 0 ≤ a) (rp : 0 < r) (ln : 0 ≤ L)
    {S E : Set Ω} (sm : MeasurableSet S) (em : MeasurableSet E) (se : S ⊆ E)
    (pass : ∀ x ∈ S, a + r < position μ f x → strict ξ f G x ≤ a)
    (bound : Localized μ ξ f G E a r L) :
    μ.real S ≤ a + (1+2*L)*r := by
  obtain ⟨j,jh⟩ := pow_unbounded_of_one_lt ((1-a)/r) (by norm_num : (1:ℝ)<2)
  have top : 1 ≤ a + (2:ℝ)^j * r := by linarith only [(div_lt_iff₀ rp).mp jh]
  let U := {x | position μ f x ≤ a+r}
  have sub : S ⊆ U ∪ (S ∩ {x | a+r < position μ f x}) :=
    fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,show a+r < position μ f x from lt_of_not_ge h⟩
  have c := zone_sum μ ξ f G fm gm low high an rp ln sm em se pass bound j le_rfl top
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    ((add_le_add (position_bound μ f high (add_nonneg an rp.le)) c).trans_eq (by field_simp;ring))

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
