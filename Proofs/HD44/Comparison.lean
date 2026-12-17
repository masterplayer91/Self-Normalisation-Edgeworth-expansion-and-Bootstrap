import HD44.Width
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
open Wild45 (W₁ W₂)

theorem choose_prices (M : ℝ) (en : 0 < η) (K : ℝ) :
    ∃ J δ, 0 < δ ∧ Prices η M J (locationCost η K) 1 δ := by
  let T := locationCost η K
  have tp := cost_pos en K
  let J := max 4 (max T (max (millsPrice (observedCost M T) T)
    (max (millsPrice (wc M T 4) T) (4 + priceConst 1 0 0 M / (η/(8*T))))))
  refine ⟨J,η/8/T,div_pos (by positivity) tp,?_⟩
  have l : η/8/T*T = η/8 := div_mul_cancel₀ _ tp.ne'
  refine ⟨?_,?_,?_,?_,?_,(mul_comm _ _).trans_le l.le,le_rfl⟩ <;>
    unfold J T <;> simp [le_max_iff]

def bracket (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t d : ℝ) :=
  fit ν (trim x) (t-d) ≤ d+fit ν x t ∧ fit ν x t ≤ d+fit ν (trim x) (t+d)

/-- A single width controls all padded levels and both conditional CDFs. -/
def compares (x : Rows n p) (η d : ℝ) :=
  0 ≤ d ∧ ∀ t, η/4 ≤ t-d →
    (rawRank (trim x) ≤ t-d → rawRank x ≤ t) ∧
    (rawRank x ≤ t → rawRank (trim x) ≤ t+d) ∧
    bracket W₁ x t d ∧ bracket W₂ x t d

theorem simple (x : Rows n p) (en : 0 < η) (d : 1 ≤ b) : compares x η b := by
  have r (y : Rows n p) : rawRank y ≤ 1 := by
    unfold rawRank cubeRank; split <;> exact measureReal_le_one
  have c (ν : ProbabilityMeasure ℝ) (t) : bracket ν x t b := by
    exact ⟨measureReal_le_one.trans (d.trans (le_add_of_nonneg_right measureReal_nonneg)),
      measureReal_le_one.trans (d.trans (le_add_of_nonneg_right measureReal_nonneg))⟩
  exact ⟨zero_le_one.trans d, fun t e =>
    ⟨fun _ => (r x).trans (by linarith),fun _ => (r _).trans (by linarith),c _ t,c _ t⟩⟩

theorem compare_good
    (price : Prices η M J T A δ) (std : standardRows P)
    (mn : 0 ≤ M) (en : 0 < η) (rs : goalRate n p < 1)
    (sm : (4+2*M)*mu n p < 1) (l : 1 ≤ logInv n p) (gauss : p*gaussTail s ≤ T)
    (h : Location n p s T) (chart : lowerChart P n M 4 s η)
    {ω : Weights p C} (dom : dominates ω) {x : Rows n p}
    (ok : x ∉ excluded P n M A δ s (η/4) ω) :
    compares x η (scale J A * budget n 0 ω x) := by
  have jp : 0 ≤ J := by linarith [price.base]
  have g : good P M A δ ω x := by by_contra q;exact ok (Or.inl q)
  have st : bothStable (changed x) s (η/4) x (trim x) := by by_contra q;exact ok (Or.inr q)
  have b := gauss.trans price.wide
  have pos := shift_positive jp ω x A
  have del := shift_enough jp dom x A
  refine ⟨pos,?_⟩
  intro t ht
  have m := observed_move jp dom b st A ht
  refine ⟨m.1,m.2,?_,?_⟩
  · exact cdf_bracket b jp del pos ht (risk_le jp dom g
      (fitted_tails price Wild45.weight1 support1 ac1 std mn en rs sm l gauss h chart dom g))
  · exact cdf_bracket b jp del pos ht (risk_le jp dom g
      (fitted_tails price Wild45.weight2 support2 ac2 std mn en rs sm l gauss h chart dom g))

end Mill
end HD44.Six
