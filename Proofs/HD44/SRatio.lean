import HD44.SRatioPrice
import HD44.SCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open Counts Counts.SparseRank
open Winner (dot freq)
open Steps
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {p n m k : ℕ} [NeZero n] [NeZero m] {I : Finset (Fin p)} {b l c B H A L q : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V} {S₀ : Set (Vec n)} {U : Fin p → Vec n}


/-- A single Gaussian energy controls all linear and quadratic coordinates.
The constant term covers the linear coordinates near zero. -/
theorem mixEnvelope (n : ℕ) :
    Laplace.Envelope (freq n) mixFeature (fun z => 1 + dot z z) := by
  refine ⟨?_,fun z => add_nonneg zero_le_one (Tilt.dot_pos z),?_,?_⟩
  · rintro (⟨j,k⟩|i)
    · exact (measurable_pi_apply j).mul (measurable_pi_apply k)
    · exact measurable_pi_apply i
  · intro a z
    have s (i : Fin n) : z i ^ 2 ≤ 1 + dot z z := by
      rw [pow_two]
      exact (single_le_sum (f:=fun k => z k*z k)
        (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    rcases a with ⟨j,k⟩|i
    · exact Tilt.mul_le_energy (s j) (s k)
    · have so : (1:ℝ)^2 ≤ 1 + dot z z := by simp [Tilt.dot_pos]
      simpa only [mul_one] using Tilt.mul_le_energy (s i) so
  · refine ((Tilt.prod_int n).const_mul (exp (1/4))).congr (Eventually.of_forall fun z => ?_)
    simp only [← exp_add,add_div]

theorem mixPot_smooth (ms : MeasurableSet S₀) : ContDiffAt ℝ ∞ (mixPot S₀) 0 :=
  gaussianPot_smooth (mixEnvelope n) ms

theorem mixPot_zero (n : ℕ) : mixPot (Set.univ : Set (Vec n)) 0 = 1 :=
  by simp [mixPot,Laplace.transform,Laplace.val]

variable {E : V → Feat n → ℝ}

/-- Relative jet bound through differential order ten for the Gaussian
probability ratio with simultaneous linear and quadratic perturbations. -/
theorem ratio_cost (ms : MeasurableSet S₀) (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (cp : 0 < c) (cq : c ≤ q) (ne : I.Nonempty) (bn : 0 ≤ b) (ln : 0 ≤ l)
    (base : exp (-(l*I.card)*(1+q^2)) ≤ (freq n).real S₀)
    (size : ∀ i ∈ I,dot (U i) (U i) ≤ b/q^2) (ap : 1 ≤ A) (len : vs.length ≤ 10)
    (bd : ∀ z : Vec n,∀ us : List V,us.Sublist vs →
      |jet us (fun u => Laplace.lin mixFeature z (E u)) x| ≤ A^I.card * envelopeRoot I U z ^ 2) :
    |jet vs (fun y => mixPot S₀ (E y) / mixPot Set.univ (E y)) x| ≤
      ratioPrice c b l A ^ I.card * (freq n).real S₀ :=
  ratio_cost_of_envelope (mixEnvelope n) ms sm ez cp cq ne bn ln base size ap len bd

end HD44.Six.Osc.Cubic.Observed.Canon
