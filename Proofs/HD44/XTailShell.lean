import HD44.XTailEnvelope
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


def shellSet (F : Mat p) (I : Finset (Fin p)) (s y : Vec p) :=
  {z : Vec p | ∀ i ∈ I, y i < s i * (∑ l,z l * rowsOf F l i)}

theorem shell_meas (F : Mat p) (I : Finset (Fin p)) (s y : Vec p) :
    MeasurableSet (shellSet F I s y) := by
  unfold shellSet
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by fun_prop)

theorem shell_moved (L : Controlled (rowsOf F) I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1)
    (y : Vec p) (q a : ℝ) :
    {z | a • L.map (move s 2 q) + z ∈ shellSet F I s y} =
      shellSet F I s (fun i => y i - a*(2/q)) := by
  ext z
  change (∀ i ∈ I,y i < s i * Tilt.col (rowsOf F) i (a • L.map (move s 2 q) + z)) ↔
    (∀ i ∈ I,y i - a*(2/q) < s i * Tilt.col (rowsOf F) i z)
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [move_col L ss z i hi,sub_lt_iff_lt_add]

theorem shell_compare (L : Controlled (rowsOf F) I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1)
    (qp : 0 < q) (hn : 0 ≤ h) (hq : q*h ≤ 2) (y : Vec p) :
    (freq p).real (shellSet F I s (fun i => y i - h)) -
    (freq p).real (shellSet F I s (fun i => y i + h)) ≤
      q*h * exp (dot (L.map (move s 2 q)) (L.map (move s 2 q))/2) *
      (freq p).real (shellSet F I s (fun i => y i - 2/q)) := by
  have b := Tiles.shell_translate (show 0 ≤ q*h/2 by positivity)
    (show q*h/2 ≤ 1 by linarith) (L.map (move s 2 q)) (shell_meas F I s y)
  have e : (q*h/2)*(2/q) = h := by field_simp
  have f := shell_moved L ss y q 1
  rw [one_smul,one_mul] at f
  rw [shell_moved L ss y q, shell_moved L ss y q, f, show 2*(q*h/2) = q*h by ring] at b
  simpa only [neg_mul,e,sub_neg_eq_add] using b

theorem shell_cost (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (L : Controlled (rowsOf F) I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1) :
    exp (dot (L.map (move s 2 q)) (L.map (move s 2 q))/2) ≤
      exp ((4/κ*2^2)/(levelFloor T)^2/2) ^ I.card := by
  rw [← exp_nat_mul,exp_le_exp]
  have fp := level_pos loc.Ap
  have a := (move_energy kp law fac L ss 2 q).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos fp)
      (pow_le_pow_left₀ fp.le (location_lower loc) 2))
  refine (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

def rimPrice (C T κ : ℝ) :=
  exp ((4/κ*2^2)/(levelFloor T)^2/2) * thresholdPrice (C+2) T κ

theorem shell_minor (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (ss : ∀ i ∈ I, |s i| = 1)
    (hy : ∀ i ∈ I, q - C/q ≤ y i) (hn : 0 ≤ h) (hq : q*h ≤ 2) :
    (freq p).real {z | (∀ i ∈ I, y i - h < s i * (∑ l,z l*rowsOf F l i)) ∧
      ¬ (∀ i ∈ I, y i + h < s i * (∑ l,z l*rowsOf F l i))} ≤
      rimPrice C T κ ^ I.card * (q*h) * joint (table F q) I := by
  let A := shellSet F I s (fun i => y i - h)
  let B := shellSet F I s (fun i => y i + h)
  have sub : B ⊆ A := by
    intro z hz i hi
    exact lt_of_le_of_lt (by linarith : y i - h ≤ y i + h) (hz i hi)
  change (freq p).real (A \ B) ≤ _
  rw [measureReal_diff sub (shell_meas _ _ _ _)]
  obtain ⟨L⟩ := Tilt.Jet.controlled_pop kp law fac I
  have cost := shell_cost kp law fac loc L ss
  have top := threshold_bound kp law fac loc ne ss (C := C+2)
    (y:=fun i => y i - 2/q) (fun i hi => by rw [add_div]; linarith only [hy i hi])
  have non : 0 ≤ q*h := mul_nonneg loc.sp.le hn
  refine (shell_compare L ss loc.sp hn hq y).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left cost non) top measureReal_nonneg
    (mul_nonneg non (by positivity))).trans_eq ?_
  rw [rimPrice,mul_pow]
  ring

end HD44.Six.Counts.SparseRank.Pop
