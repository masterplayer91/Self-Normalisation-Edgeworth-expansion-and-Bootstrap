import SelfNormalized.Section833Guard
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {B L τ r g s : ℝ}

omit [MeasurableSpace α] in
theorem block_nonneg {F : Forms ι α} {f : α → ℝ} {m : (Fin n → α) → α}
    (x : Fin n → α) (τ d : ℝ) : 0 ≤ F.meanWidth f τ d m x := by
  have e : 0 ≤ empirical (expandedU F.envelope f) x := by
    unfold empirical
    refine div_nonneg (sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
    exact add_nonneg (F.bounded (x i)).nonneg (by positivity)
  have a : 0 ≤ F.meanCost (m x) := by
    unfold Forms.meanCost
    exact sum_nonneg fun i _ => by positivity
  unfold Forms.meanWidth
  positivity

theorem price_pair {W U V Z t j : ℝ}
    (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (rp : 0 < r) (rd : r ≤ D) (gn : 0 ≤ g) (gb : g ≤ B*√D)
    (sl : 1+|s| ≤ L*√D) (wn : 0 ≤ W) (un : 0 ≤ U)
    (h : |r*V - r*Z| ≤ charge (6*M) M τ*(r^2/n)+ r*(W+U)) :
    |g*(V-Z)| ≤ pad n D M τ B L W (t^2)/√D + pad n D M τ B L U (j^2)/√D := by
  have x := (pad_control n mn bn ln dn rp.le rd gn gb sl wn
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl τ t).1
  have y := (pad_control n mn bn ln dn rp.le rd gn gb sl un
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl τ j).1
  rw [←mul_sub,abs_mul,abs_of_pos rp] at h
  have h' : |V-Z| ≤ charge (6*M) M τ*(r/n)+W+U := by
    apply le_of_mul_le_mul_left _ rp
    exact h.trans_eq (by ring)
  have e : 0 ≤ g*(charge (6*M) M τ*(r/n)) :=
    mul_nonneg gn (mul_nonneg (charge_pos mn τ) (by positivity))
  rw [abs_mul,abs_of_nonneg gn]
  refine (mul_le_mul_of_nonneg_left h' gn).trans ?_
  linarith only [x,y,e]

def closeBand (Z w : α → ℝ) (s : ℝ) := {x | |Z x-s| ≤ w x}

/-- Strict and non-strict cutoffs are both allowed. No conditional
independence between the fitted polynomial and the data is needed. -/
theorem transfer [IsProbabilityMeasure μ] (E : Set α) (V Z w : α → ℝ)
    (s θ : ℝ) (h : ∀ x ∉ E, |V x - Z x| ≤ w x)
    (lo : μ.real {x | V x < s} ≤ θ) (hi : θ ≤ μ.real {x | V x ≤ s}) :
    |θ-μ.real {x | Z x ≤ s}| ≤ μ.real E + μ.real (closeBand Z w s) := by
  let A := E ∪ closeBand Z w s
  have z (x) (hx : x ∉ A) : |V x-Z x| < |Z x-s| :=
    (h x fun e => hx (Or.inl e)).trans_lt (lt_of_not_ge fun i => hx (Or.inr i))
  have t : {x | Z x ≤ s} ⊆ {x | V x < s} ∪ A := by
    intro x i
    by_cases o : x ∈ A
    · exact Or.inr o
    have b := z x o
    change Z x ≤ s at i
    rw [abs_of_nonpos (sub_nonpos.mpr i)] at b
    exact Or.inl (show V x < s by linarith only [(abs_lt.mp b).2])
  have u : {x | V x ≤ s} ⊆ {x | Z x ≤ s} ∪ A := by
    intro x i
    by_cases o : x ∈ A
    · exact Or.inr o
    left
    change Z x ≤ s
    by_contra! y
    have b := z x o
    rw [abs_of_pos (sub_pos.mpr y)] at b
    change V x ≤ s at i
    linarith only [i,(abs_lt.mp b).1]
  have a : μ.real A ≤ μ.real E + μ.real (closeBand Z w s) := measureReal_union_le ..
  have q := (measureReal_mono (μ:=μ) t).trans ((measureReal_union_le ..).trans (add_le_add lo a))
  have r' := (measureReal_mono (μ:=μ) u).trans ((measureReal_union_le ..).trans (add_le_add le_rfl a))
  exact abs_le.mpr ⟨by linarith only [q],by linarith only [r',hi]⟩
#print axioms transfer

end OrdinaryWildThreeHalves.Calibration
