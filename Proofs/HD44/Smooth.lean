import HD44.FaceWindow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open GaussianPair (locationCost)

/-- No stability probabilities, cutoff or Gaussian location estimates remain.
This structure still needs to be constructed from the statistical assumptions. -/
structure SmoothData (P : RowLaw p) (n : ℕ) (η a M C J A L δ : ℝ) where
  ω : Weights p C
  dom : dominates ω
  h : Rows n p → ℝ → ℝ
  g : Rows n p → ℝ → ℝ
  size : ∀ x, good P M A δ ω x → |h x a| ≤ J * √(budget n 0 ω x)
  first : ∀ x, good P M A δ ω x → expansion Wild45.W₁ x ω η a J A
    (corrected Wild45.W₁ (h x) (g x))
  second : ∀ x, good P M A δ ω x → expansion Wild45.W₂ x ω η a J A
    (corrected Wild45.W₂ (h x) (g x))
  ref : Set (Rows n p)
  population : Sandwich (sample P n) p ref a (L*goalRate n p)
  cap : ℝ
  cap_le : cap ≤ 1
  face : Fin p → Rows n p → ℝ
  meas : ∀ j, Measurable (face j)
  two : ∀ j, TwoFixed P (face j) cap L
  prices : Fin p → Weights p C
  brackets : ∀ x, good P M A δ ω x →
    (∀ j, min cap (L^2*budget n 0 (prices j) x) < face j x) →
    ∀ t, |t-(a-h x a)| ≤ (9*L+scale J A)*budget n 0 ω x →
      (rawRank (trim x) ≤ t ↔ x ∈ ref)


def SmoothCore (η M κ K b ρ C J A L δ τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), Nonempty (SmoothData P n η a M C J A L δ)

/-- Conditional coverage reduction. The remaining hypothesis SmoothCore
concerns only the smooth trimmed expansion, its transfer, and face estimates. -/
theorem theorem44_of_smooth {τ : ℝ} (q : Constants η J A L δ)
    (price : Prices η M J (locationCost η K) A δ) (l : 1 ≤ L)
    (eu : η < 1/2) (mn : 0 ≤ M) (cn : 0 ≤ C) (kn : 0 ≤ κ) (kp : 0 < K)
    (tp : 0 < τ) (core : SmoothCore η M κ K b ρ C J A L δ τ) :
    HD44.Target η M κ K b ρ := by
  refine theorem44_of_local q price l eu mn cn (lt_min tp (limit_pos η M K mn)) ?_
  intro n p nn pp rs P law a ha
  obtain ⟨rt,rz⟩ := lt_min_iff.mp rs
  obtain ⟨d⟩ := core n p rt P law a ha
  obtain ⟨s,loc,g,chart⟩ := select mn q.eta kn kp law.std law.spec rz
  unfold limit at rz
  have rs1 := (smallness mn (lt_min_iff.mp rz).2).1
  exact ⟨⟨s,g,loc,chart,d.ω,d.dom,d.h,d.g,d.size,d.first,d.second,d.ref,d.population,
    d.cap,d.cap_le,d.face,
    fun j => no_freezing (d.meas j) (d.two j) rs1,d.prices,d.brackets⟩⟩

end Mill
end HD44.Six
