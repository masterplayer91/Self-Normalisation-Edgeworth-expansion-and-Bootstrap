import HD44.STransBump
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Counts.SparseRank
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly (Coord Arr Square Pair backward forward feature energy liftRow fixed)
open TrialPoly.Resolvent (precision)
open Winner (dot freq)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows p p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {x₀ : Slot p → ℝ} {diag : Bool}

open TrialPoly (pullback pullback_cov extend)
open TrialPoly.Affine (deviation imageMass)

theorem affine_diag_hits {Q : CovArray p} {M : Square p}
    {a : Vec p} (L : Tilt.Lift D I) (s : ℝ)
    (ap : ∀ i, 0 < a i) (hp : ∀ i, 0 < Q i i)
    (cov : M * Mᵀ = 1 + extend L (deviation D a Q)) :
    hits (localRows Q I).2 s I =
      blockEvent (localRows Q I).2 I s Q 0 0 := by
  have h : ∃ f, submatch Q I f := by
    refine ⟨⟨p,pullback D M a⟩,?_⟩
    intro i hi j hj
    change gram (pullback D M a) i j = Q i j
    rw [pullback_cov L cov hi hj,deviation,Matrix.of_apply,add_sub_cancel,
      mul_div_cancel_left₀ _ (mul_ne_zero (ap i).ne' (ap j).ne')]
  have spec : submatch Q I (localRows Q I) := by
    rw [localRows,dif_pos h]
    exact h.choose_spec
  unfold hits blockEvent
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  have d : columnNorm (localRows Q I).2 j = √(Q j j) := by
    rw [norm_gram,spec _ hj _ hj]
  simp only [linCol,d,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
    lt_div_iff₀ (Real.sqrt_pos.mpr (hp j)),Pi.zero_apply,add_zero]

/-- The same affine image represents the diagonal branch and the branch
with fixed numerator covariance and two independent mean increments. -/
theorem affine_gauss (L : Tilt.Lift D I) (u : Full p) {M : Square p}
    (us : 0 < u.2) (hu : ∀ i, 0 < moved P n u i i ∧ 0 < scale P n D r u i)
    (cov : M * Mᵀ = 1 + extend L (affineBump P n D r diag u)) :
    gauss P n diag I u = imageMass (fixed D I r) M (affineShift P n L r diag u) := by
  have h : ∀ j ∈ I,u.2 * √(moved P n u j j) * scale P n D r u j = r * columnNorm D j := by
    intro j _
    rw [scale,mul_div_cancel₀ _ (mul_ne_zero us.ne' (sqrt_pos.mpr (hu j).1).ne')]
  have e := TrialPoly.Affine.event_pullback (N:=numer P n diag u) L
    (affineFirst diag u) (affineSecond diag u) (fun j _ => (hu j).2) h cov
  refine Eq.trans ?_ e
  cases diag
  · rfl
  · exact affine_diag_hits L u.2 (fun i => (hu i).2) (fun i => (hu i).1) cov

end HD44.Six.Osc.Cubic.Observed.Canon
