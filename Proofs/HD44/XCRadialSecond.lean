import HD44.XCRadial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}
attribute [local irreducible] chart radial


theorem radial_second (std : standardRows P) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T a) (j : Fin p) :
    iteratedFDeriv ℝ 2 (chart n F q a j) 0 ![radial n F,radial n F] =
      -cut n (rowsOf F) q a / 4 := by
  let f := chart n F q a j
  let d := radial n F
  let u := cut n (rowsOf F) q a
  have sm : ContDiffAt ℝ ∞ f 0 := chart_smooth cen j
  have dt := (hasDerivAt_id' (0:ℝ)).smul_const d
  have sm' : DifferentiableAt ℝ (fderiv ℝ f) ((0:ℝ) • d) := by
    rw [zero_smul]
    exact (sm.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have lhs := (sm'.hasFDerivAt.comp_hasDerivAt 0 dt).clm_apply (hasDerivAt_const (0:ℝ) d)
  have rhs := ((hasDerivAt_const (0:ℝ) (1:ℝ)).div
    ((((hasDerivAt_id' (0:ℝ)).const_add 1).sqrt (by norm_num)).const_mul 2)
    (by norm_num)).mul_const u
  have hc := (sm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have tm : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
    simpa using dt.continuousAt.tendsto
  have h : (fun s : ℝ => fderiv ℝ f (s • d) d) =ᶠ[𝓝 0] (fun s => 1/(2*√(1+s))*u) := by
    filter_upwards [tm.eventually hc,lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with s hs sp
    exact radial_first_aux d (hs.differentiableAt le_rfl)
      (fun _ hs => chart_radial std fac q a j hs) (by linarith)
  have w := lhs.unique (rhs.congr_of_eventuallyEq h)
  simp only [zero_smul,one_smul,map_zero,Function.comp_apply,zero_add,add_zero,sqrt_one] at w
  rw [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change fderiv ℝ (fderiv ℝ f) 0 d d = -u/4
  rw [w]
  ring

end HD44.Six.Counts.SparseRank.Pop
