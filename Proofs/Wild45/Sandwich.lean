import Wild45.Signed
import Wild45.Experiment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- The score and the random cutoff are calculated on the same sample. -/
def score (R : Rule) (x : Rows n 1) :=
  match R with
  | .single T _ | .doubleFit T _ => maximum T x
  | .twoRun .. => rank x

def critical (R : Rule) (η a : ℝ) (x : Rows n 1) :=
  match R with
  | .single T ν => cutoff (wild ν) T x a
  | .doubleFit T ν => cutoff (wild ν) T x (calibratedLevel (wild ν) T x η a)
  | .twoRun ν₁ ν₂ => combine (rankCut ν₁ x a) (rankCut ν₂ x a)

def limitCritical (R : Rule) (η u a : ℝ) :=
  match R with
  | .single T ν => limitCut ν T u a
  | .doubleFit T ν => limitCut ν T u (limitLevel ν T η u a)
  | .twoRun ν₁ ν₂ => combine (rankLimitCut ν₁ u a) (rankLimitCut ν₂ u a)

def reference (R : Rule) (u t : ℝ) :=
  match R with
  | .single T _ | .doubleFit T _ => shiftCDF T u t
  | .twoRun .. => scoreCDF u t

theorem exact_rule (R : Rule) (η a : ℝ) (n : ℕ) :
    event R η a n = {y : Rows n 1 | score R y ≤ critical R η a y} := by
  cases R <;> rfl

theorem exact_action (R : Rule) (η u a : ℝ) :
    action R η u a = reference R u (limitCritical R η u a) := by
  cases R <;> rfl

def avg (u : ℝ) (E : Set (Rows n 1)) :=
  (∑ i, signedMass (amplitude u n) E i) / (n : ℝ)

theorem avg_union {E F H : Set (Rows n 1)} (u : ℝ) (sub : E ⊆ F ∪ H) :
    avg u E ≤ avg u F + avg u H := by
  unfold avg
  rw [←add_div, ←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  unfold signedMass
  exact (measureReal_mono (Set.preimage_mono sub)).trans
    (measureReal_union_le _ _)

def probScore (R : Rule) (u t : ℝ) (n : ℕ) :=
  avg u {y : Rows n 1 | score R y ≤ t}

def badCut (R : Rule) (η a u δ : ℝ) (n : ℕ) :=
  avg u {y : Rows n 1 | δ < |critical R η a y - limitCritical R η u a|}

/-- No independence between the test statistic and the critical value. -/
theorem sandwich (R : Rule) (η a u δ : ℝ) (n : ℕ) :
    probScore R u (limitCritical R η u a - δ) n ≤
      signedCoverage R η a u n + badCut R η a u δ n ∧
    signedCoverage R η a u n ≤
      probScore R u (limitCritical R η u a + δ) n + badCut R η a u δ n := by
  unfold signedCoverage
  rw [exact_rule]
  constructor
  · apply avg_union
    intro y hy
    simp only [Set.mem_union, Set.mem_setOf_eq] at hy ⊢
    by_cases h : δ < |critical R η a y - limitCritical R η u a|
    · exact Or.inr h
    · exact Or.inl (by linarith [(abs_le.mp (le_of_not_gt h)).1])
  · apply avg_union
    intro y hy
    simp only [Set.mem_union, Set.mem_setOf_eq] at hy ⊢
    by_cases h : δ < |critical R η a y - limitCritical R η u a|
    · exact Or.inr h
    · exact Or.inl (by linarith [(abs_le.mp (le_of_not_gt h)).2])

/-- Two separate limit checks for a signed spike. CDF convergence is
needed only at deterministic points around the limiting boundary. -/
structure Boundary (R : Rule) (η a u : ℝ) : Prop where
  score_limit : ∀ t, Tendsto (probScore R u t) atTop (𝓝 (reference R u t))
  cut_limit : ∀ δ : ℝ, 0 < δ → Tendsto (badCut R η a u δ) atTop (𝓝 0)
  continuous : ContinuousAt (reference R u) (limitCritical R η u a)

theorem signed_limit {R : Rule} {u : ℝ} (b : Boundary R η a u) :
    Tendsto (signedCoverage R η a u) atTop (𝓝 (action R η u a)) := by
  rw [exact_action]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let z := limitCritical R η u a
  have e3 : 0 < ε/3 := by positivity
  obtain ⟨d,dp,h⟩ := Metric.continuousAt_iff.mp b.continuous (ε/3) e3
  have low := h (x:=z-d/2) (by
    change dist (z-d/2) z < d
    rw [Real.dist_eq, sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (half_pos dp)]
    exact half_lt_self dp)
  have high := h (x:=z+d/2) (by
    change dist (z+d/2) z < d
    rw [Real.dist_eq, add_sub_cancel_left,abs_of_pos (half_pos dp)]
    exact half_lt_self dp)
  filter_upwards [Metric.tendsto_nhds.mp (b.score_limit (z-d/2)) _ e3,
    Metric.tendsto_nhds.mp (b.score_limit (z+d/2)) _ e3,
    Metric.tendsto_nhds.mp (b.cut_limit _ (half_pos dp)) _ e3] with n lo hi bad
  have bd := sandwich R η a u (d/2) n
  simp only [Real.dist_eq, abs_lt] at low high lo hi bad ⊢
  dsimp only [z] at low high lo hi
  constructor <;> linarith

end Wild45
#print axioms Wild45.sandwich
#print axioms Wild45.signed_limit
