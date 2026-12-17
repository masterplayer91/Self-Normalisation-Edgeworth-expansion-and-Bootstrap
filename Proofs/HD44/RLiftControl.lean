import HD44.RLiftEstimate
import HD44.ObsPolyLift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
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
variable {x y : Vec p}

open Matrix
open Winner (dot)
open HD44.Six.Osc.Cubic.Observed (withinChart normalized diag_pos)
variable [NeZero p] [NeZero n]

theorem controlled_pop (kp : 0 < κ) (law : Laws P M κ K β ρ) (fac : Factor P F)
    (I : Finset (Fin p)) : Nonempty (Controlled (rowsOf F) I (4/κ)) := by
  have sy : (corrMat P).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,corrMat]
    exact corr_symm P _ _
  have el : elliptic (corrMat P) (κ/2) := by
    intro x
    exact (mul_le_mul_of_nonneg_right (half_le_self kp.le) (dot_nn x)).trans (pop_elliptic law.spec x)
  apply controlled_minor kp sy el (d:=1) zero_lt_one
  · intro i _ j _
    rw [div_one]; exact (fac i j).symm
  · intro i _
    rw [unit_population law.std fac]
    norm_num

theorem chart_norm_bounds (std : standardRows P) (r : Regime n p M κ)
    (cl : withinChart P n M (gram D)) (j : Fin p) :
    0 < columnNorm D j ∧ columnNorm D j ^ 2 ≤ 2*(n:ℝ) := by
  have pos := diag_pos std r cl j
  have b := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cl j j)).trans r.cap
  rw [(std j).2,abs_le] at b
  rw [norm_gram,Real.sq_sqrt pos.le]
  refine ⟨Real.sqrt_pos.mpr pos,?_⟩
  apply (div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)).mp
  linarith only [b.2]

theorem controlled_chart (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (r : Regime n p M κ) (cl : withinChart P n M (gram D)) (hi : I.card ≤ order n p) :
    Nonempty (Controlled D I (4/κ)) := by
  rcases I.eq_empty_or_nonempty with h|ne
  · subst I
    exact ⟨⟨0,by simp,by simp [dot]⟩⟩
  have ch := HD44.Six.Osc.Cubic.Observed.chart mn r cl hi
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec ch.sym dp ch.near r.patchable ne
  apply controlled_minor kp ch.sym el (d:=n) (by exact_mod_cast NeZero.pos n)
  · intro i he j hj
    simp [patch,he,hj,normalized]
  · exact fun j _ => chart_norm_bounds law.std r cl j

theorem controlled_fit (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K β ρ)
    (r : Regime n p M κ) (cl : Mill.closeGram P M 4 Y) (hi : I.card ≤ order n p) :
    Nonempty (Controlled Y I (4/κ)) :=
  controlled_chart mn kp law r cl hi

end HD44.Six.Counts.SparseRank.Tilt.Jet
