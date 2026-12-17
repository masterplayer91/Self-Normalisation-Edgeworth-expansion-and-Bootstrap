import SelfNormalized.Section818ShortBase
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t : ℝ}

variable {d : ℝ}

/-- Dyadic one-sided tests for central levels plus a single terminal test. -/
def Terminal (E : Set Ω) (a r L d : ℝ) : Prop :=
  (∀ t : ℝ, (∃ k : ℕ, t = (2:ℝ)^k*r) → t < d → shortTest μ ξ f G E (zone μ f a t) a r L t) ∧
  shortTest μ ξ f G E {x|a+d<position μ f x} a r L d

theorem short_sum (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (rp : 0 < r) (ln : 0 ≤ L) (dr : r ≤ d)
    {S E : Set Ω} (sm : MeasurableSet S) (em : MeasurableSet E) (se : S ⊆ E)
    (pass : ∀ x ∈ S, a + r < position μ f x → strict ξ f G x ≤ a)
    (bound : Terminal μ ξ f G E a r L d) (j : ℕ) (tr : r ≤ t) (dy : ∃ k : ℕ, t = (2:ℝ)^k*r)
    (top : d ≤ (2:ℝ)^j * t) :
    μ.real (S ∩ {x | a+t < position μ f x}) ≤ 2*L*r^2/t + L*r^2/d := by
  have tp := rp.trans_le tr
  have dp := rp.trans_le dr
  have last := short_price μ ξ f G fm gm dp sm em se
    (measurableSet_lt (measurable_const (a:=a+d)) (position_meas μ f fm))
    (fun x hx=>pass x hx.1 (lt_of_le_of_lt (add_le_add le_rfl dr) hx.2)) bound.2
  have done' (t:ℝ) (tp:0<t) (h:d≤t) :
      μ.real (S ∩ {x | a+t < position μ f x}) ≤ 2*L*r^2/t + L*r^2/d := by
    have sub : S ∩ {x | a+t < position μ f x} ⊆ S ∩ {x | a+d < position μ f x} :=
      fun x hx=>⟨hx.1,show a+d<position μ f x from lt_of_le_of_lt (add_le_add le_rfl h) hx.2⟩
    exact (measureReal_mono sub).trans (last.trans (le_add_of_nonneg_left (by positivity)))
  induction j generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at top
    exact done' t tp top
  | succ j ih =>
    rcases le_or_gt d t with u|u
    · exact done' t tp u
    have sub : S ∩ {x | a+t < position μ f x} ⊆
        S ∩ zone μ f a t ∪ (S ∩ {x | a+2*t < position μ f x}) := by
      intro x hx
      rcases le_or_gt (position μ f x) (a+2*t) with h|h
      · exact Or.inl ⟨hx.1,hx.2,h⟩
      · exact Or.inr ⟨hx.1,h⟩
    have h₁ := short_price μ ξ f G fm gm tp sm em se (zone_meas μ f fm a t)
      (fun x hx=>pass x hx.1 (lt_of_le_of_lt (add_le_add le_rfl tr) hx.2.1)) (bound.1 t dy u)
    have dy' : ∃ k : ℕ, 2*t = (2:ℝ)^k*r := by
      obtain ⟨k,hk⟩ := dy
      exact ⟨k+1,by rw [hk,pow_succ',mul_assoc]⟩
    have h₂ := ih (t:=2*t) (by linarith) dy' (by rw [pow_succ,mul_assoc] at top;exact top)
      (by positivity)
    exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
      ((add_le_add h₁ h₂).trans_eq (by field_simp;ring))

theorem rank_short (fm : Measurable f) (gm : Measurable (Function.uncurry G))
    (high : ∀ x, f x ≤ 1)
    (an : 0 ≤ a) (rp : 0 < r) (ln : 0 ≤ L) (dr : r ≤ d)
    {S E : Set Ω} (sm : MeasurableSet S) (em : MeasurableSet E) (se : S ⊆ E)
    (pass : ∀ x ∈ S, a + r < position μ f x → strict ξ f G x ≤ a)
    (bound : Terminal μ ξ f G E a r L d) :
    μ.real S ≤ a + (1+3*L)*r := by
  obtain ⟨j,jh⟩ := pow_unbounded_of_one_lt (d/r) (by norm_num : (1:ℝ)<2)
  have top : d ≤ (2:ℝ)^j * r := by linarith only [(div_lt_iff₀ rp).mp jh]
  let U := {x | position μ f x ≤ a+r}
  have sub : S ⊆ U ∪ (S ∩ {x | a+r < position μ f x}) :=
    fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,show a+r < position μ f x from lt_of_not_ge h⟩
  have c := short_sum μ ξ f G fm gm rp ln dr sm em se pass bound j le_rfl ⟨0, by simp⟩ top
  have last : L*r^2/d ≤ L*r := (div_le_iff₀ (rp.trans_le dr)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left dr (mul_nonneg ln rp.le)])
  rw [show 2*L*r^2/r = 2*L*r by field_simp; ring] at c
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    ((add_le_add (position_bound μ f high (add_nonneg an rp.le)) c).trans (by linarith only [last]))

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
