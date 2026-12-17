import HD44.PerturbTail
import HD44.TaylorTarget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {σ h : ℝ}
open Set

def escaped (I : Finset (Fin p)) (h : ℝ) :=
  {z : Vec p | ∃ j ∈ I, h < |z j|}

theorem escaped_mass (I : Finset (Fin p)) (hn : 0 ≤ h) :
    (freq p).real (escaped I h) ≤ I.card * (2*exp (-(h^2/2))) := by
  let e := fun j : Fin p => fun i : Fin p => if i = j then (1:ℝ) else 0
  have dot_one (j : Fin p) (z : Vec p) : dot (e j) z = z j := by
    simp [dot,e]
  have d (j : Fin p) : dot (e j) (e j) = 1 := by simp [dot_one,e]
  let E := fun j : Fin p => {z : Vec p | h < |z j|}
  have one (j : Fin p) : (freq p).real (E j) ≤ 2*exp (-(h^2/2)) := by
    have t := abs_tail (e j) (c:=h^2/2) (b:=h) hn (by rw [d]; nlinarith)
    simpa only [E,dot_one] using t
  have sub : escaped I h ⊆ ⋃ j ∈ I, E j := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := hz
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hz⟩⟩
  refine (measureReal_mono sub).trans ((measureReal_biUnion_finset_le I E).trans ?_)
  exact (sum_le_sum fun j _ => one j).trans_eq (by simp)

def hit (D G : Fin p → Ω → ℝ) (I : Finset (Fin p)) : Set Ω :=
  {x | ∀ j ∈ I,G j x < D j x}

/-- X is the signed score before taking the absolute value. The same auxiliary
Gaussian vector is used to widen and narrow the chart-restricted block. -/
def smoothHit (X G : Fin p → Ω → ℝ) (I : Finset (Fin p)) (chart : Set Ω)
    (σ r : ℝ) : Set (Ω × Vec p) :=
  {y | y.1 ∈ chart ∧ ∀ j ∈ I, G j y.1 + r < |X j y.1 + σ*y.2 j|}

def blurred (μ : Measure Ω) (X G : Fin p → Ω → ℝ) (I : Finset (Fin p))
    (chart : Set Ω) (σ r : ℝ) :=
  (μ.prod (freq p)).real (smoothHit X G I chart σ r)

/-- Smoothing without any density assumption on the original scores. -/
theorem gaussian_bracket {X D G : Fin p → Ω → ℝ} (chart : Set Ω)
    (exactD : ∀ j x, D j x = |X j x|) (I : Finset (Fin p))
    (sn : 0 ≤ σ) (hn : 0 ≤ h) :
    let τ := μ.real chartᶜ + I.card * (2*exp (-(h^2/2)))
    blurred μ X G I chart σ (2*σ*h) - τ ≤ μ.real (hit D G I) ∧
    μ.real (hit D G I) ≤ blurred μ X G I chart σ (-(2*σ*h)) + τ := by
  let Q := μ.prod (freq p)
  let P := hit D G I ×ˢ (Set.univ : Set (Vec p))
  let bad := (chartᶜ ×ˢ (Set.univ : Set (Vec p))) ∪ ((Set.univ : Set Ω) ×ˢ escaped I h)
  have orig : Q.real P = μ.real (hit D G I) := by simp [Q,P,measureReal_prod_prod]
  have err : Q.real bad ≤ μ.real chartᶜ + I.card * (2*exp (-(h^2/2))) := by
    refine (measureReal_union_le _ _).trans ?_
    simpa [Q,measureReal_prod_prod] using add_le_add_right (escaped_mass I hn) (μ.real chartᶜ)
  have ok (y : Ω × Vec p) (hy : y ∉ bad) :
      y.1 ∈ chart ∧ ∀ j ∈ I, abs (|X j y.1 + σ*y.2 j| - D j y.1) ≤ 2*σ*h := by
    have cy : y.1 ∈ chart := by
      by_contra he
      exact hy (Or.inl ⟨he,Set.mem_univ _⟩)
    refine ⟨cy,?_⟩
    intro j hj
    have hyj : |y.2 j| ≤ h := le_of_not_gt fun hh =>
      hy (Or.inr ⟨Set.mem_univ _,j,hj,hh⟩)
    rw [exactD]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg sn]
    nlinarith [mul_le_mul_of_nonneg_left hyj sn]
  dsimp only
  rw [←orig]
  constructor
  · rw [sub_le_iff_le_add]
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le P bad).trans (add_le_add_left err _))
    intro y hy
    by_cases e : y ∈ bad
    · exact Or.inr e
    refine Or.inl ⟨?_,Set.mem_univ _⟩
    intro j hj
    linarith [hy.2 j hj,(abs_le.mp ((ok y e).2 j hj)).2]
  · refine le_trans (measureReal_mono ?_)
      ((measureReal_union_le (smoothHit X G I chart σ (-(2*σ*h))) bad).trans (add_le_add_left err _))
    intro y hy
    by_cases e : y ∈ bad
    · exact Or.inr e
    refine Or.inl ⟨(ok y e).1,?_⟩
    intro j hj
    linarith [hy.1 j hj,(abs_le.mp ((ok y e).2 j hj)).1]
end SparseRank
end Counts
end HD44.Six
