import HD44.TrialFromLow
import HD44.RMass
import HD44.RLiftControl
import HD44.RLiftPricesCore
import HD44.WYoung

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y D : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T t M κ K b ρ S C sign r : ℝ} {s : Vec p}

/-- Move a signed face by two units on the reciprocal-quantile scale. -/
def thresholdVector (n : ℕ) (s : Vec p) (q : ℝ) : Vec p :=
  fun j => s j * (2 * √(n:ℝ) / q)

theorem threshold_energy (kp : 0 < κ) (L : Controlled D I (4/κ))
    (low : ∀ j, √((n:ℝ)/2) ≤ columnNorm D j) (ss : ∀ i ∈ I, |s i| = 1) (q : ℝ) :
    dot (L.map (thresholdVector n s q)) (L.map (thresholdVector n s q)) ≤
      (32/κ)*I.card/q^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have a (j : Fin p) (hj : j ∈ I) :
      (thresholdVector n s q j / columnNorm D j)^2 ≤ 8/q^2 := by
    have cn := (Real.sqrt_pos.mpr (half_pos np)).trans_le (low j)
    rw [div_pow,thresholdVector,mul_pow,←sq_abs (s j),ss j hj,one_pow,one_mul,
      div_pow,mul_pow,Real.sq_sqrt np.le,div_right_comm]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_iff₀ (sq_pos_of_pos cn)]
    linarith only [(Real.sqrt_le_iff.mp (low j)).2]
  refine (L.bound _).trans ((mul_le_mul_of_nonneg_left (sum_le_sum a)
    (by positivity : 0 ≤ 4/κ)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  ring

theorem threshold_lower (Y : Rows n p) (W : Weights p C) (qp : 0 < q)
    (sn : 0 ≤ S) (hs : |sign| ≤ 1) (rq : |r| * q ≤ 1) (M t : ℝ) (i : Fin p) :
    boundAt (trim Y) q t i - 2/q ≤ TrialPoly.center Y W q t S M sign i + r := by
  have hn : 0 ≤ trialCost S M := by unfold trialCost slotC; positivity
  have c : 0 ≤ columnShift Y q (trialCost S M) (budget n 0 W Y) i :=
    div_nonneg (le_min zero_le_one
      (mul_nonneg hn (add_nonneg (budget_pos le_rfl W Y).le (cc_nn _ _)))) qp.le
  have u : columnShift Y q (trialCost S M) (budget n 0 W Y) i ≤ 1/q :=
    div_le_div_of_nonneg_right (min_le_left ..) qp.le
  have a := (abs_le.mp ((le_div_iff₀ qp).mpr rq)).1
  unfold TrialPoly.center
  rw [show 2/q = 1/q+1/q by ring]
  linarith only [a,u,mul_le_mul_of_nonneg_right (abs_le.mp hs).1 c]

theorem threshold_entry {y : Vec p} (L : Controlled D I (4/κ)) (sy : safe D)
    (ss : ∀ i ∈ I, |s i| = 1) (lo : ∀ i ∈ I, boundAt D q t i - 2/q ≤ y i) :
    {z : Vec n | ∀ i ∈ I, y i < s i*(∑ l,z l*D l i)/√(n:ℝ)} ⊆
      {z | ∀ i ∈ I, cut n D q t < |linCol D i (z + L.map (thresholdVector n s q))|} := by
  intro z hz i hi
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have np' := Real.sqrt_pos.mpr np
  have cn : 0 < columnNorm D i := lt_of_le_of_ne (Real.sqrt_nonneg _) (sy i).symm
  let v := thresholdVector n s q
  have e : Tilt.col D i (z+L.map v) = Tilt.col D i z + v i := by
    rw [← L.right v i hi]
    simp [Tilt.col,add_mul,sum_add_distrib]
  have a : s i * Tilt.col D i (z+L.map v) / √(n:ℝ) = s i * Tilt.col D i z / √(n:ℝ) + 2/q := by
    have vs : s i * v i = 2/q * √(n:ℝ) := by
      dsimp only [v,thresholdVector]
      rw [←mul_assoc,←sq,←sq_abs,ss i hi,one_pow,one_mul]; ring
    rw [e,mul_add,add_div,vs,mul_div_cancel_right₀ _ np'.ne']
  have m : cut n D q t * columnNorm D i / √(n:ℝ) <
      s i * Tilt.col D i (z+L.map v) / √(n:ℝ) := by
    rw [a]
    exact sub_lt_iff_lt_add.mp ((lo i hi).trans_lt (hz i hi))
  have h := ((div_lt_div_iff_of_pos_right np').mp m).trans_le (le_abs_self _)
  rw [abs_mul,ss i hi,one_mul] at h
  rw [linCol,abs_div,abs_of_pos cn,lt_div_iff₀ cn]
  exact h

def thresholdPrice (η M T κ : ℝ) :=
  (2*exp (youngCost (levelFloor T) (32/κ) (massFactor η T (4/κ)))) * fittedBase M T κ

theorem thresholdPrice_one (η M : ℝ) (kp : 0 < κ) (tu : 1 ≤ T) :
    1 ≤ thresholdPrice η M T κ := by
  refine one_le_mul_of_one_le_of_one_le ?_ (fittedBase_one kp (zero_le_one.trans tu) M)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr
    (youngCost_nn (level_pos tu) (by positivity) (massFactor_nn (by positivity))))

/-- A threshold at most two reciprocal quantiles below the fitted cut
costs a constant per selected coordinate, uniformly in the sample size. -/
theorem threshold_minor (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (reg : Mill.design P M Y) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (ss : ∀ i ∈ I, |s i| = 1) {y : Vec p}
    (hy : ∀ i ∈ I, boundAt (trim Y) q t i - 2/q ≤ y i) :
    (freq n).real {z | ∀ i ∈ I, y i < s i * (∑ l,z l*trim Y l i)/√(n:ℝ)} ≤
      thresholdPrice η M T κ ^ I.card * joint (table F q) I := by
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small reg mn (show (1:ℝ) ≤ 4 by norm_num)
  have h := Tilt.fitted_central mn ep kp ku law loc lo rs reg pa
  obtain ⟨L⟩ := Tilt.Jet.controlled_fit mn kp law rg cl io
  have cost := threshold_energy kp L (GaussianPair.norm_lower law.std cl rg.cap) ss q
  have bn : 0 ≤ 4/κ := by positivity
  have base := Tilt.Jet.diagonal_below h loc bn ne L
  have top := (cut_diagonal mn ep kp ku law fac loc lo rs cl pa).2.2 I io
  let E := {z | ∀ i ∈ I, cut n (trim Y) q t < |linCol (trim Y) i z|}
  have me : MeasurableSet E := by
    dsimp [E]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by unfold linCol; fun_prop)
  have u := young_relative (level_pos loc.Ap) (location_lower loc) (by positivity)
    (massFactor_nn (η := η) (T := T) bn) cost me ne.card_pos base
  refine (measureReal_mono (threshold_entry L h.gate.safeX ss hy)).trans (u.trans ?_)
  conv_rhs => rw [thresholdPrice,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans top) (by positivity)

theorem threshold_bound (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (reg : Correction.Regular P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (ss : ∀ i ∈ I, |s i| = 1) (W : Weights p C)
    (sn : 0 ≤ S) (hs : |sign| ≤ 1) (rq : |r| * q ≤ 1) :
    (freq n).real {z | ∀ i ∈ I, TrialPoly.center Y W q t S M sign i + r <
      s i * (∑ l,z l*trim Y l i)/√(n:ℝ)} ≤
      thresholdPrice η M T κ ^ I.card * joint (table F q) I :=
  threshold_minor mn ep kp ku law fac loc lo rs pa reg.reg ne io ss
    (y := fun i => TrialPoly.center Y W q t S M sign i + r)
    (fun i _ => threshold_lower Y W loc.sp sn hs rq M t i)

end HD44.Six.Counts.SparseRank.Tiles
