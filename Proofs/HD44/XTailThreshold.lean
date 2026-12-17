import HD44.WShift
import HD44.WThreshold
import HD44.XGBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}


open Tilt.Jet in
/-- A uniform lower bound at q, independent of the fitted chart. -/
theorem intersection_lower (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (L : Controlled (rowsOf F) I (4/κ)) :
    exp (-(massFactor 1 T (4/κ)*I.card)*(1+q^2)) ≤ joint (table F q) I := by
    have sy := population_safe law.std fac
    rw [←population_hits law.std fac]
    refine (step_exponent (by positivity) ne).trans ?_
    refine le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
      (step_cost sy L I))) (by norm_num : (0:ℝ) ≤ 4)) ?_
    let E := {z | ∀ i ∈ I, q < |linCol (rowsOf F) i z|}
    have me : MeasurableSet E := by
      dsimp [E]
      simp_rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const (by unfold linCol; fun_prop)
    let v := stepVector (rowsOf F) I q 1 T
    apply shift_lower me (L.map v)
    have bulk := half_cube sy loc
    rw [cubeRank, if_neg (not_exists.mpr sy)] at bulk
    refine bulk.trans (measureReal_mono ?_)
    intro z hz j hj
    have e : Tilt.col (rowsOf F) j (L.map v+z) = v j + Tilt.col (rowsOf F) j z := by
      rw [←L.right v j hj]
      simp only [Tilt.col, Pi.add_apply,add_mul,sum_add_distrib]
    have g := hz j
    have cn := unit_population law.std fac j
    change |linCol (rowsOf F) j z| ≤ bulkFactor T * q at g
    rw [linCol,cn,div_one] at g
    rw [linCol,cn,div_one]
    apply lt_of_lt_of_le _ (le_abs_self _)
    change q < Tilt.col (rowsOf F) j _
    rw [e]
    simp only [v,stepVector,shiftFactor,Tilt.side,if_pos hj,one_mul,cn,mul_one]
    have cq := mul_le_mul_of_nonneg_right (cutFactor_one zero_lt_one
      (zero_lt_one.trans_le loc.Ap)) loc.sp.le
    change |Tilt.col (rowsOf F) j z| ≤ _ at g
    linarith only [cq,loc.sp,(abs_le.mp g).1]

def move (s : Vec p) (C q : ℝ) : Vec p := fun j => s j * (C/q)

theorem move_energy (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (L : Controlled (rowsOf F) I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1) (C q : ℝ) :
    dot (L.map (move s C q)) (L.map (move s C q)) ≤
      (4/κ*C^2)*I.card/q^2 := by
  have a (j : Fin p) (hj : j ∈ I) :
      (move s C q j / columnNorm (rowsOf F) j)^2 ≤ C^2/q^2 := by
    rw [unit_population law.std fac,div_one,move,mul_pow,←sq_abs (s j),ss j hj,
      one_pow,one_mul,div_pow]
  refine (L.bound _).trans ((mul_le_mul_of_nonneg_left (sum_le_sum a)
    (by positivity : 0 ≤ 4/κ)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  ring

theorem move_col (L : Controlled (rowsOf F) I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1)
    (z : Vec p) (i : Fin p) (hi : i ∈ I) (C q a : ℝ) :
    s i * Tilt.col (rowsOf F) i (a • L.map (move s C q) + z) =
    s i * Tilt.col (rowsOf F) i z + a*(C/q) := by
  let v := move s C q
  have ed : Tilt.col (rowsOf F) i (a • L.map v + z) =
      a * Tilt.col (rowsOf F) i (L.map v) + Tilt.col (rowsOf F) i z := by
    simp only [Tilt.col,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_sum,mul_assoc]
  have vs : s i * v i = C/q := by
    dsimp only [v,move]
    rw [←mul_assoc,←sq,←sq_abs,ss i hi,one_pow,one_mul]
  rw [ed,L.right v i hi,mul_add,mul_left_comm (s i) a,vs, add_comm]

def thresholdPrice (C T κ : ℝ) :=
  2 * exp (Tiles.youngCost (levelFloor T) (4/κ*C^2) (massFactor 1 T (4/κ)))

theorem thresholdPrice_pos (C T κ : ℝ) : 0 < thresholdPrice C T κ := by
  unfold thresholdPrice
  positivity

theorem threshold_bound (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (ss : ∀ i ∈ I, |s i| = 1)
    (hy : ∀ i ∈ I, q - C/q ≤ y i) :
    (freq p).real {z | ∀ i ∈ I, y i < s i*(∑ l,z l*rowsOf F l i)} ≤
      thresholdPrice C T κ ^ I.card * joint (table F q) I := by
  obtain ⟨L⟩ := Tilt.Jet.controlled_pop kp law fac I
  have cost := move_energy kp law fac L ss C q
  have bn : 0 ≤ 4/κ := by positivity
  have base := intersection_lower kp law fac loc ne L
  let E := {z | ∀ i ∈ I, q < |linCol (rowsOf F) i z|}
  have me : MeasurableSet E := by
    dsimp [E]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by unfold linCol; fun_prop)
  rw [←population_hits law.std fac] at base ⊢
  refine le_trans (measureReal_mono ?_) (Tiles.young_relative (level_pos loc.Ap)
    (location_lower loc) (by positivity) (massFactor_nn (η := 1) (T := T) bn) cost me ne.card_pos base)
  intro z hz i hi
  rw [linCol,unit_population law.std fac,div_one]
  have e := move_col L ss z i hi C q 1
  rw [one_smul, one_mul, add_comm (L.map _)] at e
  have m := (sub_lt_iff_lt_add.mp ((hy i hi).trans_lt (hz i hi)))
  change q < s i * Tilt.col (rowsOf F) i z + C/q at m
  rw [←e] at m
  have f := m.trans_le (le_abs_self _)
  rw [abs_mul,ss i hi,one_mul] at f
  exact f

end HD44.Six.Counts.SparseRank.Pop
