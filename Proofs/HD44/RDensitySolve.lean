import HD44.RDensitySolveMinor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}

open Matrix
open Uniform.Cubic (On extendI)
open Tilt.Jet (minor_cost minor_pairing)
variable [NeZero p] [NeZero n] {s : Vec p} {Q : Mat p}


/-- Canonical signed tilt on a fitted principal minor. No invertibility
of the full sample covariance is required. -/
theorem solve_fit (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (r : Regime n p M κ) (cl : Mill.closeGram P M 4 Y) (hi : I.card ≤ order n p)
    (hs : ∀ i ∈ I, |s i| = 1) (x : I → ℝ) :
    ∃ θ : Vec p, On θ I ∧
      (∀ i ∈ I, (∑ j, (s i * gram Y i j / (n:ℝ) * s j) * θ j) = extendI I x i) ∧
      ∑ j, θ j^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := by
  rcases I.eq_empty_or_nonempty with h|ne
  · subst I
    refine ⟨0,fun _ _ => rfl,by simp,?_⟩
    simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    positivity
  have ch := scatter_chart mn r cl hi
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec ch.sym dp ch.near r.patchable ne
  obtain ⟨θ,ht,sol,bd⟩ := solve_matrix kp ch.sym el I hs x
  refine ⟨θ,ht,?_,bd⟩
  intro i he
  refine Eq.trans ?_ (sol i he)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · simp only [patch,he,hj,and_self,if_true,scatter,mul_div_assoc]
  · simp only [ht j hj,mul_zero]

theorem solve_pop (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (I : Finset (Fin p)) (hs : ∀ i ∈ I, |s i| = 1) (x : I → ℝ) :
    ∃ θ : Vec p, On θ I ∧
      (∀ i ∈ I, (∑ j, (s i * corrMat P i j * s j) * θ j) = extendI I x i) ∧
      ∑ j, θ j^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 := by
  have sy : (corrMat P).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,corrMat]
    exact corr_symm P _ _
  have el : elliptic (corrMat P) (κ/2) := by
    intro x
    exact (mul_le_mul_of_nonneg_right (half_le_self kp.le) (dot_nn x)).trans
      (pop_elliptic law.spec x)
  exact solve_matrix kp sy el I hs x

end HD44.Six.Counts.SparseRank.Tiles
