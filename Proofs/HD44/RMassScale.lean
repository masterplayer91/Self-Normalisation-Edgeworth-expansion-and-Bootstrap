import HD44.RMass
import HD44.ObsPolyLow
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

open HD44.Six.Osc.Cubic.Observed (withinChart norm_lower_of_chart)
variable {P : RowLaw p} {F : Mat p} {Y : Rows n p} {M : ℝ}

/-- A common conversion for horizontal directions, vertical derivatives
and central thresholds, independent of sample size and dimension. -/
def scaleFactor (η T : ℝ) := max (cutFactor η T) (2*(T+1))

theorem scaleFactor_one (η : ℝ) (tp : 1 ≤ T) : 1 ≤ scaleFactor η T :=
  le_trans (show 1 ≤ 2*(T+1) by linarith only [tp]) (le_max_right _ _)

theorem cut_scale (ctrl : Central n D q η T α) (loc : Location n p q T) :
    cut n D q α ≤ scaleFactor η T * q :=
  (cut_multiple ctrl loc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) loc.sp.le)

theorem inv_scale (η : ℝ) (loc : Location n p q T) : q⁻¹ ≤ scaleFactor η T := by
  have qp := loc.sp
  have tp := zero_lt_one.trans_le loc.Ap
  refine le_trans ?_ (le_max_right _ _)
  rw [inv_le_iff_one_le_mul₀ qp,mul_comm _ q]
  have h := TrialPoly.location_lower loc
  exact (div_le_iff₀ (by positivity : 0 < 2*(T+1))).mp h

theorem scaleFactor_sq (η : ℝ) (tp : 1 ≤ T) : 2*T ≤ scaleFactor η T^2 := by
  have l : 2*(T+1) ≤ scaleFactor η T := le_max_right _ _
  exact (le_trans (by linarith only [] : 2*T ≤ 2*(T+1)) l).trans
    (le_self_pow₀ (scaleFactor_one η tp) (by decide))

theorem pop_scale (η : ℝ) (std : standardRows P) (fac : Factor P F)
    (loc : Location n p q T) (j : Fin p) :
    q ≤ scaleFactor η T * √(Dsize n p) * columnNorm (rowsOf F) j := by
  rw [unit_population std fac,mul_one]
  have sn := zero_lt_one.trans_le (scaleFactor_one η loc.Ap)
  have dn := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt dn.le]
  exact loc.up.trans (mul_le_mul_of_nonneg_right
    ((show T ≤ 2*T by linarith only [loc.Ap]).trans (scaleFactor_sq η loc.Ap)) dn.le)

theorem chart_scale (η : ℝ) (std : standardRows P) (g : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2) (loc : Location n p q T) (j : Fin p) :
    q ≤ scaleFactor η T * mu n p * columnNorm D j := by
  have sn := zero_lt_one.trans_le (scaleFactor_one η loc.Ap)
  have dn := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have mp := mu_pos (n:=n) (p:=p)
  have cn := norm_lower_of_chart std g small j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cn (by positivity : 0 ≤ scaleFactor η T * mu n p))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)/2)]
  refine loc.up.trans ?_
  have u := mul_le_mul_of_nonneg_right (scaleFactor_sq η loc.Ap) dn.le
  rw [←mu_sq] at u ⊢
  linarith only [u]

theorem fit_scale (η : ℝ) (std : standardRows P) (g : closeGram P M 4 Y)
    (small : widthGram n p M 4 ≤ 1/2) (loc : Location n p q T) (j : Fin p) :
    q ≤ scaleFactor η T * mu n p * columnNorm Y j :=
  chart_scale η std (D:=Y) g small loc j

end HD44.Six.Counts.SparseRank.Tilt.Jet
