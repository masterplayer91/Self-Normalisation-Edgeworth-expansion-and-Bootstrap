import HD44.RMassShift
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
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {q η T α b : ℝ}
variable [NeZero n] [NeZero m] [NeZero p]

/-- Each signed sector contains a translated copy of a Gaussian cube of
probability at least one half, with shift energy bounded on the minor. -/
theorem signed_below (ctrl : Central n D q η T α) (loc : Location n p q T)
    (bn : 0 ≤ b) (ne : I.Nonempty) (L : Controlled D I b) (J : Finset (Fin p)) :
    exp (-(massFactor η T b*I.card)*(1+q^2)) ≤
      (freq m).real (baseSet D I J (fun j => cut n D q α * columnNorm D j)) := by
  refine (step_exponent bn ne).trans ?_
  refine le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (step_cost ctrl.gate.safeX L J))) (by norm_num : (0:ℝ) ≤ 4)) ?_
  apply shift_lower (baseSet_meas ..) (L.map (stepVector D J q η T))
  have h := half_cube ctrl.gate.safeX loc
  rw [cubeRank,if_neg (not_exists.mpr ctrl.gate.safeX)] at h
  exact h.trans (measureReal_mono (step_entry ctrl loc L J))

/-- Absolute intersections inherit the signed lower bound without a
factor depending on the ambient dimension. -/
theorem diagonal_below (ctrl : Central n D q η T α) (loc : Location n p q T)
    (bn : 0 ≤ b) (ne : I.Nonempty) (L : Controlled D I b) :
    exp (-(massFactor η T b*I.card)*(1+q^2)) ≤ diagonal n D q α I := by
  refine (signed_below ctrl loc bn ne L I).trans (measureReal_mono ?_)
  intro z hz j hj
  have h := hz j hj
  simp only [side,if_pos hj,one_mul] at h
  have cn : 0 < columnNorm D j :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (ctrl.gate.safeX j).symm
  exact lt_of_lt_of_le ((lt_div_iff₀ cn).mpr h) (le_abs_self _)

end HD44.Six.Counts.SparseRank.Tilt.Jet
