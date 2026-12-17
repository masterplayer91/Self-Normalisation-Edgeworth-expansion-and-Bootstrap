import HD44.EmpiricalSlots
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

/-- A concrete polynomial in the covariance, third and fourth empirical
slots. A missing factor means one. The same coordinate or slot may be
used repeatedly. -/
structure Tensor (p : ℕ) where
  count : ℕ
  constant : ℝ
  w : Fin count → ℝ
  label : Fin count → Fin 3 → Option (Slot p)

namespace Tensor
variable (g : Tensor p)
def eval (P : RowLaw p) (x : Rows n p) :=
  g.constant + (∑ i,g.w i * (entry P x (g.label i 0) * entry P x (g.label i 1) *
    entry P x (g.label i 2)))/√(Dsize n p)

structure Bounded (n : ℕ) (A : ℝ) : Prop where
  total : ∑ i,|g.w i| ≤ A
  number : (g.count:ℝ) ≤ exp (A*Dsize n p)

include mn mom in
theorem mixed (rs : goalRate n p ≤ 1) (ap : 1+4*M ≤ A) (h : g.Bounded n A) :
    ∃ u : Mixed p, u.Bounds n P A ∧ (g.eval P : Rows n p → ℝ) = u.face := by
  choose f hf eq using empirical_input mn mom rs
  let w : Mixed p := ⟨g.count,g.constant,g.w,fun i => f (g.label i 0),
    fun i => f (g.label i 1),fun i => f (g.label i 2)⟩
  refine ⟨w,⟨by linarith,h.total,h.number,fun i => centered_weaken (hf _) ap,
    fun i => centered_weaken (hf _) ap,fun i => centered_weaken (hf _) ap⟩,?_⟩
  funext x
  simp only [w,Mixed.face,eval,eq]
end Tensor

def Empirical (P : RowLaw p) (A : ℝ) (F : Faces n p) :=
  ∀ j, ∃ g : Tensor p, g.Bounded n A ∧ F j = g.eval P

include mn mom in
theorem polynomial_of_empirical (rs : goalRate n p ≤ 1) (ap : 1+4*M ≤ A)
    (f : Empirical P A F) : PolynomialFaces P (3*A) F := by
  apply polynomial_of_mixed
  intro j
  obtain ⟨g,h,u⟩ := f j
  obtain ⟨y,b,e⟩ := g.mixed mn mom rs ap h
  exact ⟨y,b,u.trans e⟩

def radius (M A T b ρ : ℝ) := min 1 (range M (normCost (3*A) M) T b ρ)
def cost (M A T b ρ : ℝ) := stripFee T M b ρ (price (normCost (3*A) M) T)

theorem radius_pos (mn : 0 ≤ M) (tp : 1 ≤ T) (bp : 0 < b) (ru : ρ < 1) (A : ℝ) :
    0 < radius M A T b ρ := lt_min zero_lt_one (range_pos mn tp bp ru _)

/-- Full frozen-row strip estimate for the actual scaled empirical slots.
The bounds on the coefficients are deterministic. -/
theorem empirical_thin (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (ap : 1+4*M ≤ A)
    (f : Empirical P A F) (small : goalRate n p < radius M A T b ρ) (j : Fin p) :
    Thin P (guard q T F j) 1 (cost M A T b ρ) :=
  polynomial_thin mn bp ru law loc (polynomial_of_empirical mn law.mom loc.small ap f) small j

theorem empirical_two (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (ap : 1+4*M ≤ A)
    (f : Empirical P A F) (small : goalRate n p < radius M A T b ρ)
    (j : Fin p) (i k : Fin n) (ne : i ≠ k) (z : Vec p × Vec p) (u : goalRate n p ≤ t) :
    (sample P n).real {x | guard q T F j (update2 i k (x,z)) ≤ min 1 t} ≤
      cost M A T b ρ * t / p :=
  (empirical_thin mn bp ru law loc ap f small j).two i k ne z t u

end Cubic
end Osc
end HD44.Six
