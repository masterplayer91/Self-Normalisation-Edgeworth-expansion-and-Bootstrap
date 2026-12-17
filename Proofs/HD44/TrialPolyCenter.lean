import HD44.TrialPolyFloor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

theorem bound_floor (ctrl : Control D q η T δ) (pa : padded η t)
    (norm : √((n:ℝ)/2) ≤ columnNorm D j) :
    q/2 ≤ boundAt D q t j := by
  have qp := ctrl.gate.qp
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have c := (cut_of_gate (n:=n) ctrl.gate ctrl.size ctrl.bound pa).1
  have h : √(n:ℝ)/2 ≤ √((n:ℝ)/2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt np.le]
    linarith
  rw [boundAt,le_div_iff₀ (Real.sqrt_pos.mpr np)]
  exact (show q/2*√(n:ℝ) = q*(√(n:ℝ)/2) by ring).trans_le
    (mul_le_mul c (h.trans norm) (by positivity) (qp.le.trans c))

theorem center_lower (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ)
    (hn : 0 ≤ H) (dom : dominates ω) (ok : good P M 1 δ ω Y)
    (ds : δ ≤ shiftLimit T H) (pa : padded η t) (ss : |s| ≤ 1) (j : Fin p) :
    levelFloor T/4 ≤ boundAt (trim Y) q t j + s*columnShift Y q H (budget n 0 ω Y) j := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small ok.1 mn (show (1:ℝ) ≤ 4 by norm_num)
  have g := uniform_control mn ep kp ku law loc lo rs cl
  have z := bound_floor g pa (GaussianPair.norm_lower law.std cl r.cap j)
  have h := shift_small loc hn dom ok ds j
  have c : 0 ≤ columnShift Y q H (budget n 0 ω Y) j :=
    div_nonneg (le_min zero_le_one
      (mul_nonneg hn (add_nonneg (budget_pos le_rfl ω Y).le (cc_nn _ _)))) loc.sp.le
  linarith only [location_lower loc,z,h,mul_le_mul_of_nonneg_right (abs_le.mp ss).1 c]

theorem invoice_dom {F : Mat p} (ap : 1 ≤ A) (we : ω.w = invoice F q A) :
    dominates ω := by
  intro j
  rw [we,invoice]
  have nn := (uniformWeights p).nn j
  exact le_add_of_nonneg_left (add_nonneg nn (expenses_nn ap F q j))

theorem curve_central (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4) (hz : calm Y M 4 ξ)
    {v : ℝ} (hv : v ∈ unitSeg) :
    Tilt.Central n (interpolate Y ξ v) q η T t := by
  have cl := close_curve reg hw hz hv
  have h := uniform_control mn ep kp ku law loc lo rs cl
  have r := regime mn kp (lt_min_iff.mp rs).1
  exact Tilt.central h.gate (Tilt.fit_regular mn kp law r cl) h.size h.bound pa

end HD44.Six.Counts.SparseRank.TrialPoly
