import SelfNormalized.Section823RunEnergy
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

variable [NeZero p] {A B η a w : ℝ}

/-- The two laws and the fourth moments entering their rank expansions. -/
def runPair (ν : ProbabilityMeasure ℝ) (r : ℝ) : Prop :=
  (ν = runOneLaw ∧ r = 3) ∨ (ν = runTwoLaw ∧ r = 21/5)

/-- The functions include the factor 1/n. They may depend on the entire
observed sample. Only the laws' CDFs enter this condition. -/
def RankExpansion (x : Rows n p) (η a w A B : ℝ) (h₀ h₁ : ℝ → ℝ) : Prop :=
  ∀ (ν : ProbabilityMeasure ℝ) (r : ℝ), runPair ν r →
    let h := fun t => h₀ t + r*h₁ t
    |h a| ≤ A*√w ∧
    (∀ b ∈ Icc (η/2) (1-η/2), |h b - h a| ≤ A*√w*|b-a|) ∧
    (∀ b ∈ Icc (η/2) (1-η/2), |fittedRankCDF ν x b - (b + h b)| ≤ B*w)

def cutoffCost (A B : ℝ) : ℝ := (13/3)*(2*(B+A^2)+1)

theorem cutoffCost_pos (A : ℝ) (bn : 0 ≤ B) : 0 < cutoffCost A B := by
  unfold cutoffCost
  positivity

/-- Keep each of the displacement and bracketing radius within η/4. -/
def fitRadius (η A B : ℝ) : ℝ :=
  min ((η / (4*(1+A)))^2) (η / (4*(2*(B+A^2)+1)))

theorem fitRadius_pos (ep : 0 < η) (an : 0 ≤ A) (bn : 0 ≤ B) :
    0 < fitRadius η A B := by
  unfold fitRadius
  positivity

theorem fitRadius_bounds (ep : 0 < η) (an : 0 ≤ A) (bn : 0 ≤ B)
    (wn : 0 ≤ w) (sm : w ≤ fitRadius η A B) :
    A*√w ≤ η/4 ∧ 2*(B*w+(A*√w)^2)+w ≤ η/4 := by
  obtain ⟨first, second⟩ := le_min_iff.mp sm
  have le := Real.sqrt_le_sqrt first
  rw [Real.sqrt_sq (by positivity), le_div_iff₀ (by positivity)] at le
  rw [le_div_iff₀ (by positivity)] at second
  rw [mul_pow, Real.sq_sqrt wn]
  constructor
  · linarith only [le, Real.sqrt_nonneg w]
  · linarith only [second]

/-- Inversion at a good design for both actual laws, without continuity
or any assumption about the quantiles or location of trial endpoints. -/
theorem run_cutoff_of_cdfs (x : Rows n p) (h₀ h₁ : ℝ → ℝ)
    (ep : 0 < η) (eu : η < 1/2) (cent : a ∈ Icc η (1-η))
    (an : 0 ≤ A) (bn : 0 ≤ B) (wp : 0 < w) (sm : w ≤ fitRadius η A B)
    (fit : RankExpansion x η a w A B h₀ h₁) :
    |(8*runQuantile runOneLaw x a - 5*runQuantile runTwoLaw x a)/3 -
        (a - (h₀ a + h₁ a))| ≤ cutoffCost A B*w := by
  obtain ⟨asize, bsize⟩ := fitRadius_bounds ep an bn wp.le sm
  have ha : a ∈ Icc (η/2) (1-η/2) := ⟨by linarith [cent.1], by linarith [cent.2]⟩
  have eq : cutoffCost A B*w = (13/3)*(2*(B*w+(A*√w)^2)+w) := by
    rw [mul_pow, Real.sq_sqrt wp.le]
    unfold cutoffCost
    ring
  rw [eq]
  apply two_run_rank_cutoff _ _ x _ a (A*√w) (B*w) w h₀ h₁ ha
    (by positivity) (by linarith) (by positivity) wp
  intro ν r choice
  obtain ⟨bound, lip, approx⟩ := fit ν r choice
  refine ⟨bound, lip, approx, ?_⟩
  intro t ht
  obtain ⟨lo, hi⟩ := abs_le.mp (bound.trans asize)
  have non : 0 ≤ 2*(B*w+(A*√w)^2)+w := by positivity
  rcases ht with h | h
  · rw [h]
    exact ⟨by linarith [cent.1], by linarith [cent.2]⟩
  · rw [show t = 1 from h]
    exact ⟨by linarith [cent.1], by linarith [cent.2]⟩

end SelfNormalized.TwoRunBounds
end
