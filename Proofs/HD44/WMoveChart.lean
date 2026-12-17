import HD44.WMoveResponses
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
open Osc.Cubic.Observed
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} [NeZero n] [NeZero p] {D : Rows p p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {q η T α M κ K β ρ δ A B C : ℝ} {x₀ : Slot p → ℝ}

theorem cube_transfer (ey : gram (trim Y) = gram D) (sd : safe D) (q : ℝ) :
    cubeRank (trim Y) q = cubeRank D q := by
  let S := {v : Vec p | ∀ j, |v j / columnNorm D j| ≤ q}
  have sm : MeasurableSet S := by
    unfold S
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).div_const _).abs measurable_const
  have norm (j) : columnNorm (trim Y) j = columnNorm D j := by
    rw [norm_gram,ey,norm_gram]
  simp only [cubeRank,if_neg (not_exists.mpr sd),norm]
  exact law_gram ey S sm

/-- Compress the fitted Gaussian geometry to p rows and record its
canonical scatter coordinate and all selected-block control data. -/
theorem move_chart (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) :
    ∃ D : Rows p p, ∃ x₀ : Slot p → ℝ, gram (trim Y) = gram D ∧
      Osc.Cubic.Observed.scatter P n x₀ = gram D ∧ withinChart P n M (gram D) ∧
      (∀ r, padded η r → Central n D q η T r) ∧
      (∀ i, (n:ℝ)/2 ≤ gram D i i) ∧
      (∀ J : Finset (Fin p), J.card ≤ order n p → Nonempty (Controlled D J (4/κ))) := by
  obtain ⟨D,ey⟩ := Osc.Cubic.Observed.square_factor (trim Y)
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have cd : withinChart P n M (gram D) := by rw [←ey];exact cl
  have sd := safe_of_chart law.std r cd
  have sy := r.valid law.std cl
  have low : cubeRank D q ≤ η/8 := (cube_transfer ey sd q).symm.trans_le (lo _ sy cl)
  have g : Winner.Gate D q η T := ⟨sd,ep,loc.sp,zero_lt_one.trans_le loc.Ap,low,loc.price⟩
  refine ⟨D,Osc.Cubic.Observed.centered P Y,ey,(scatter_exact P Y).trans ey,cd,
    fun a pa => Tilt.central g (regular_of_chart mn kp law r cd) (window_small kp rs)
      (fun _ => error_of_chart mn kp ku law loc cd r) pa,?_,
    fun J hi => controlled_chart mn kp law r cd hi⟩
  intro i
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cd i i)).trans r.cap
  rw [(law.std i).2,abs_le] at h
  have v : (1:ℝ)/2 ≤ gram D i i / n := by linarith
  linarith only [(le_div_iff₀ np).mp v]

end HD44.Six.Counts.SparseRank.Tilt.Jet
