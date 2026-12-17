import HD44.GaussianRelative
import HD44.TrialPolyFloor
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

/-- A dimension-free multiple of the lower reference threshold. -/
def cutFactor (η T : ℝ) := 1 + Winner.span η T / TrialPoly.levelFloor T ^ 2

theorem cutFactor_one (ep : 0 < η) (tp : 0 < T) : 1 ≤ cutFactor η T :=
  le_add_of_nonneg_right (div_nonneg (Winner.span_pos ep tp).le (sq_nonneg _))

theorem cut_multiple (ctrl : Central n D q η T α) (loc : Location n p q T) :
    cut n D q α ≤ cutFactor η T * q := by
  have qt := ctrl.interior.le
  have qn := loc.sp
  have fp := TrialPoly.level_pos loc.Ap
  have h := ctrl.gate.range qt ctrl.high
  have d := (mul_le_mul_of_nonneg_left qt (sub_nonneg.mpr qt)).trans h
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ fp.le (TrialPoly.location_lower loc) 2) (sub_nonneg.mpr qt)
  have a : (cut n D q α-q) * TrialPoly.levelFloor T ^ 2 ≤ Winner.span η T * q := by
    exact b.trans (by rw [sq,←mul_assoc];exact mul_le_mul_of_nonneg_right d qn.le)
  rw [cutFactor,add_mul,one_mul,div_mul_eq_mul_div]
  linarith only [(le_div_iff₀ (sq_pos_of_pos fp)).mpr a]

def bulkFactor (T : ℝ) := 1+4*dens0*T

theorem bulkFactor_one (tp : 0 < T) : 1 ≤ bulkFactor T := by
  have dp := dens0_pos
  unfold bulkFactor
  exact le_add_of_nonneg_right (by positivity)

/-- At a constant multiple of q, the full cube already has mass at least half. -/
theorem half_cube (sy : safe D) (loc : Location n p q T) :
    1/2 ≤ cubeRank D (bulkFactor T*q) := by
  let C := bulkFactor T
  have tp := zero_lt_one.trans_le loc.Ap
  have dp := dens0_pos
  have qp := loc.sp
  have cp : 0 < C := zero_lt_one.trans_le (bulkFactor_one tp)
  have qq : q ≤ C*q := le_mul_of_one_le_left qp.le (bulkFactor_one tp)
  have e : exp (-(C*q)^2/2) ≤ exp (-q^2/2) :=
    exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ qp.le qq 2])
  have g := (Winner.survival sy (C*q)).trans
    (mul_le_mul_of_nonneg_left (gauss_price (mul_pos cp qp)) (Nat.cast_nonneg p))
  have a : 1-cubeRank D (C*q) ≤ p*(2*dens0*(exp (-q^2/2)/(C*q))) := by
    exact g.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right e (mul_pos cp qp).le) (by positivity)) (Nat.cast_nonneg p))
  have w : p*(2*dens0*(exp (-q^2/2)/(C*q))) = 2*dens0*(p*(exp (-q^2/2)/q))/C := by
    field_simp
    ring
  have b : 2*dens0*(p*(exp (-q^2/2)/q))/C ≤ 1/2 := by
    apply (div_le_iff₀ cp).mpr
    refine (mul_le_mul_of_nonneg_left loc.price (by positivity : 0 ≤ 2*dens0)).trans ?_
    unfold C bulkFactor
    linarith
  change 1/2 ≤ cubeRank D (C*q)
  linarith only [a,w,b]

end HD44.Six.Counts.SparseRank.Tilt.Jet
