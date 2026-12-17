import SelfNormalized.Section832Law
import HD44.Budget
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

open OrdinaryWildThreeHalves.AdaptiveSieve
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Sufficient tests for a scalar probability. The correction table f may
have signs. No inverse or determinant of the full scatter matrix appears. -/
structure Layers (μ : Measure Ω) (p : ℕ) (target error : ℝ) where
  S : Finset (Fin p)
  X : Ω → Finset (Fin p)
  meas : ∀ B, MeasurableSet (X ⁻¹' {B})
  w : Finset (Fin p) → ℝ
  wn : ∀ J, 0 ≤ w J
  z : ℝ
  zn : 0 ≤ z
  d : Fin p → ℝ
  dn : ∀ j, 0 ≤ d j
  u : ℕ → ℝ
  mono : Monotone u
  un : ∀ k, 0 ≤ u k
  f : Finset (Fin p) → ℝ
  m : ℕ
  mp : 1 ≤ m
  major : ∀ J ⊆ S, |f J| ≤ cover w z J
  singleton : ∀ J ⊆ S, J.card=1 → ¬admissible u d J →
    μ.real {x|J ⊆ X x} ≤ cover w z J
  cmp : ∀ J ⊆ S, J.card≤m → admissible u d J →
      |μ.real {x | J ⊆ X x} - f J| ≤ toll u d (cover w z) J
  remainder : (1/2:ℝ)^m * generating w (2*z) +
    8 * ∑ j, coeff u (cover w z) j * d j + |partialSum f S m - target| ≤ error

def Sandwich (μ : Measure Ω) (p : ℕ) (E : Set Ω) (target error : ℝ) : Prop :=
  ∃ (exc : Set Ω) (v : ℝ) (lo hi : Layers μ p target v),
    μ.real exc + v ≤ error ∧
    (∀ x, x ∉ exc → (lo.S ∩ lo.X x).card = 0 → x ∈ E) ∧
    (∀ x, x ∉ exc → x ∈ E → (hi.S ∩ hi.X x).card = 0)

theorem Layers.bound (q : Layers μ p t u) :
    |μ.real {x|(q.S ∩ q.X x).card = 0} - t| ≤ u := by
  have r := law_bound μ q.X q.meas q.mono q.un q.dn q.wn q.zn q.major
    q.singleton q.m q.mp q.cmp
  exact (abs_sub_le _ (partialSum q.f q.S q.m) _).trans
    ((add_le_add r le_rfl).trans q.remainder)

theorem Sandwich.bound {E : Set Ω} (q : Sandwich μ p E t u) :
    |μ.real E - t| ≤ u := by
  obtain ⟨F,b,l,h,cost,lw,hw⟩ := q
  have j : μ.real {x | (l.S ∩ l.X x).card = 0} ≤ μ.real F + μ.real E := by
    apply le_trans _ (measureReal_union_le _ _)
    exact measureReal_mono fun x hx => or_iff_not_imp_left.mpr (fun hf => lw x hf hx)
  have r : μ.real E ≤ μ.real F + μ.real {x | (h.S ∩ h.X x).card = 0} := by
    apply le_trans _ (measureReal_union_le _ _)
    exact measureReal_mono fun x hx => or_iff_not_imp_left.mpr (fun hf => hw x hf hx)
  apply abs_le.mpr
  constructor
  · linarith only [j,(abs_le.mp l.bound).1,cost]
  · linarith only [r,(abs_le.mp h.bound).2,cost]

/-- Generate column weights from an exponential moment of the number
of Gaussian exceedances, allowing any population dependence. -/
def layerWeights {w : Finset (Fin p) → ℝ} {u : ℕ → ℝ}
    (hw : ∀ J, 0 ≤ w J) (hu : ∀ k, 0 ≤ u k) (an : 0 ≤ a)
    (charge : ∀ k : ℕ, (k:ℝ)*u (k+1) ≤ B*b^k)
    (tail : B*generating w (b*a) ≤ C) : Weights p C :=
  ⟨coeff u (cover w a),coeff_nn hu (cover_nn hw an),(coeff_total hw an charge).trans tail⟩

end HD44
