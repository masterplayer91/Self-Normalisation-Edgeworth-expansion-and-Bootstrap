import HD44.WShellShift
import HD44.WThreshold
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y D : Rows n p}
variable {a h q t : ℝ} {s : Vec p}
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet (Controlled)
open TrialPoly (levelFloor level_pos location_lower)
variable {P : RowLaw p} {F : Mat p} {η T M κ K b ρ : ℝ}
def shellSet (D : Rows n p) (I : Finset (Fin p)) (s y : Vec p) :=
  {z : Vec n | ∀ i ∈ I, y i < s i * (∑ l,z l * D l i)/√(n:ℝ)}

theorem shell_meas (D : Rows n p) (I : Finset (Fin p)) (s y : Vec p) :
    MeasurableSet (shellSet D I s y) := by
  unfold shellSet
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (by fun_prop)

theorem shell_moved (L : Controlled D I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1)
    (y : Vec p) (q a : ℝ) :
    {z | a • L.map (thresholdVector n s q) + z ∈ shellSet D I s y} =
      shellSet D I s (fun i => y i - a*(2/q)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let v := thresholdVector n s q
  have e (z : Vec n) (i : Fin p) (hi : i ∈ I) :
      s i * Tilt.col D i (a • L.map v + z) / √(n:ℝ) =
      s i * Tilt.col D i z / √(n:ℝ) + a*(2/q) := by
    have ed : Tilt.col D i (a • L.map v + z) = a * Tilt.col D i (L.map v) + Tilt.col D i z := by
      simp only [Tilt.col,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
        mul_sum,mul_assoc]
    have vs : s i * v i = 2/q * √(n:ℝ) := by
      dsimp only [v,thresholdVector]
      rw [←mul_assoc,←sq,←sq_abs,ss i hi,one_pow,one_mul]; ring
    rw [ed,L.right v i hi,mul_add,add_div,mul_left_comm (s i) a,vs,←mul_assoc a,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr np).ne', add_comm]
  ext z
  change (∀ i ∈ I,y i < s i * Tilt.col D i (a • L.map v + z) / √(n:ℝ)) ↔
    (∀ i ∈ I,y i - a*(2/q) < s i * Tilt.col D i z / √(n:ℝ))
  exact forall_congr' fun i => forall_congr' fun hi => by rw [e z i hi,sub_lt_iff_lt_add]

theorem shell_compare (L : Controlled D I (4/κ)) (ss : ∀ i ∈ I, |s i| = 1)
    (qp : 0 < q) (hn : 0 ≤ h) (hq : q*h ≤ 2) (y : Vec p) :
    (freq n).real (shellSet D I s (fun i => y i - h)) -
    (freq n).real (shellSet D I s (fun i => y i + h)) ≤
      q*h * exp (dot (L.map (thresholdVector n s q)) (L.map (thresholdVector n s q))/2) *
      (freq n).real (shellSet D I s (fun i => y i - 2/q)) := by
  have b := shell_translate (show 0 ≤ q*h/2 by positivity)
    (show q*h/2 ≤ 1 by linarith) (L.map (thresholdVector n s q)) (shell_meas D I s y)
  have e : (q*h/2)*(2/q) = h := by field_simp
  have f := shell_moved L ss y q 1
  rw [one_smul,one_mul] at f
  rw [shell_moved L ss y q, shell_moved L ss y q, f, show 2*(q*h/2) = q*h by ring] at b
  simpa only [neg_mul,e,sub_neg_eq_add] using b

end HD44.Six.Counts.SparseRank.Tiles
