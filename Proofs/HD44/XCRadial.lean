import HD44.XCScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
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


def radial (n : ℕ) (F : Mat p) : Arr p :=
  fun u => Dsize n p * gram (rowsOf F) u.1 u.2

theorem cov_radial (n : ℕ) [NeZero n] (F : Mat p) (s : ℝ) :
    cov n F (s • radial n F) = (1+s) • gram (rowsOf F) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  funext i j
  have sy : gram (rowsOf F) j i = gram (rowsOf F) i j := by simp [gram,mul_comm]
  simp only [cov,radial,Pi.smul_apply,smul_eq_mul,sy]
  field_simp
  ring

theorem chart_radial (std : standardRows P) (fac : Factor P F) (q a : ℝ) (j : Fin p)
    {s : ℝ} (sp : 0 < 1+s) :
    chart n F q a j (s • radial n F) = √(1+s) * cut n (rowsOf F) q a := by
  rw [chart,cov_radial,level_scale n sp,level_gram]
  change √((1+s)*gram (rowsOf F) j j) * _ = _
  rw [Real.sqrt_mul sp.le,←norm_gram,unit_population std fac,mul_one]

theorem radial_first_aux {f : Arr p → ℝ} (d : Arr p) {s u : ℝ}
    (sm : DifferentiableAt ℝ f (s • d))
    (eq : ∀ r : ℝ, 0 < 1+r → f (r • d) = √(1+r)*u)
    (sp : 0 < 1+s) :
    fderiv ℝ f (s • d) d = 1/(2 * √(1+s)) * u := by
  have dt := (hasDerivAt_id' s).smul_const d
  have lhs := sm.hasFDerivAt.comp_hasDerivAt s dt
  have rhs := (((hasDerivAt_id' s).const_add 1).sqrt sp.ne').mul_const u
  have h : (fun s : ℝ => f (s • d)) =ᶠ[𝓝 s] (fun s => √(1+s)*u) := by
    filter_upwards [lt_mem_nhds (show -1 < s by linarith)] with r hr
    exact eq r (by linarith)
  simpa using lhs.unique (rhs.congr_of_eventuallyEq h)

theorem radial_first (std : standardRows P) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T a) (j : Fin p) :
    fderiv ℝ (chart n F q a j) 0 (radial n F) = cut n (rowsOf F) q a / 2 := by
  have s := (chart_smooth cen j).differentiableAt (by simp)
  have h := radial_first_aux (f:=chart n F q a j) (s:=0) (radial n F)
    (by simpa using s) (fun _ hs => chart_radial std fac q a j hs) (by norm_num)
  simp only [zero_smul,add_zero,sqrt_one] at h
  rw [h]
  ring

end HD44.Six.Counts.SparseRank.Pop
