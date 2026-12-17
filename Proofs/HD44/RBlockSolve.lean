import HD44.RBlockSolvePrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open Steps Tilt.Jet Tilt.Jet.Score
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p : ℕ} {I : Finset (Fin p)} {A B R : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {v : V → Vec p} {w : Vec p}
variable {G : Fin p → Fin p → ℝ} {H : V → Fin p → Fin p → ℝ}

/-- Uniform control of the quadratic correction on a principal block.
The vanishing perturbation reduces its fourth jet to third jets of the
local solution of the linear system. -/
theorem solve_bound (len : vs.length ≤ 4)
    (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x) (hz : H x = 0)
    (eq : ∀ i ∈ I, ∀ᶠ u in 𝓝 x, v u i = w i - ∑ j ∈ I, ∑ k ∈ I, G i j * H u j k * v u k)
    (bp : 1 ≤ B) (rp : 1 ≤ R) (bw : ∀ i ∈ I, |w i| ≤ R)
    (bg : ∀ i ∈ I, ∀ j ∈ I, |G i j| ≤ B)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B) :
    |jet vs (fun u => (1/2) * ∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) x|
      ≤ solvePrice B ^ I.card * R^2 := by
  have a := Solve.recursive len sv sh hz eq bp rp bw bg bh 3
  have rn := zero_le_one.trans rp
  have b := Solve.contraction len sv sh hz (zero_le_one.trans bp) rn
    (mul_nonneg (pow_nonneg (zero_le_one.trans (Solve.growth_one B I.card)) 3) rn)
    bw bh (fun us hu lu => a us hu (by omega))
  rw [Solve.scalar (1/2) (Solve.smooth sv sh I w),abs_mul]
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans (Solve.last I.card bp R)

end HD44.Six.Counts.SparseRank.TrialPoly
