import HD44.WShellEvent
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
def shellPrice (η M T κ : ℝ) :=
  exp ((32/κ)/(levelFloor T)^2/2) * thresholdPrice η M T κ

theorem shellPrice_one (η M : ℝ) (kp : 0 < κ) (tu : 1 ≤ T) :
    1 ≤ shellPrice η M T κ := by
  refine one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr ?_)
    (thresholdPrice_one η M kp tu)
  positivity

theorem shell_cost (kp : 0 < κ) (loc : Location n p q T)
    (L : Controlled D I (4/κ)) (low : ∀ j, √((n:ℝ)/2) ≤ columnNorm D j)
    (ss : ∀ i ∈ I, |s i| = 1) :
    exp (dot (L.map (thresholdVector n s q)) (L.map (thresholdVector n s q))/2) ≤
      exp ((32/κ)/(levelFloor T)^2/2) ^ I.card := by
  rw [← exp_nat_mul,exp_le_exp]
  have fp := level_pos loc.Ap
  have a := (threshold_energy kp L low ss q).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos fp)
      (pow_le_pow_left₀ fp.le (location_lower loc) 2))
  refine (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- Moving every threshold in the selected orthant by h costs a factor qh,
with a constant exponential only in the number of selected coordinates. -/
theorem shell_diff (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (reg : Mill.design P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (ss : ∀ i ∈ I, |s i| = 1) (hn : 0 ≤ h) (hq : q*h ≤ 2) :
    (freq n).real {z | ∀ i ∈ I, boundAt (trim Y) q t i - h <
      s i * (∑ l,z l*trim Y l i)/√(n:ℝ)} -
    (freq n).real {z | ∀ i ∈ I, boundAt (trim Y) q t i + h <
      s i * (∑ l,z l*trim Y l i)/√(n:ℝ)} ≤
      shellPrice η M T κ ^ I.card * (q*h) * joint (table F q) I := by
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small reg mn (show (1:ℝ) ≤ 4 by norm_num)
  obtain ⟨L⟩ := Tilt.Jet.controlled_fit mn kp law rg cl io
  have cost := shell_cost kp loc L (GaussianPair.norm_lower law.std cl rg.cap) ss
  have top := threshold_minor mn ep kp ku law fac loc lo rs pa reg ne io ss
    (y:=fun i => boundAt (trim Y) q t i - 2/q) (fun _ _ => le_rfl)
  have non : 0 ≤ q*h := mul_nonneg loc.sp.le hn
  refine (shell_compare L ss loc.sp hn hq (boundAt (trim Y) q t)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left cost non) top measureReal_nonneg
    (mul_nonneg non (by positivity))).trans_eq ?_
  rw [shellPrice,mul_pow]
  ring

theorem shell_minor (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (reg : Mill.design P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (ss : ∀ i ∈ I, |s i| = 1) (hn : 0 ≤ h) (hq : q*h ≤ 2) :
    (freq n).real {z | (∀ i ∈ I, boundAt (trim Y) q t i - h <
      s i * (∑ l,z l*trim Y l i)/√(n:ℝ)) ∧ ¬ (∀ i ∈ I, boundAt (trim Y) q t i + h <
      s i * (∑ l,z l*trim Y l i)/√(n:ℝ))} ≤
      shellPrice η M T κ ^ I.card * (q*h) * joint (table F q) I := by
  let A := shellSet (trim Y) I s (fun i => boundAt (trim Y) q t i - h)
  let B := shellSet (trim Y) I s (fun i => boundAt (trim Y) q t i + h)
  have sub : B ⊆ A := by
    intro z hz i hi
    exact lt_of_le_of_lt (by linarith : boundAt (trim Y) q t i - h ≤ boundAt (trim Y) q t i + h)
      (hz i hi)
  change (freq n).real (A \ B) ≤ _
  rw [measureReal_diff sub (shell_meas _ _ _ _)]
  exact shell_diff mn ep kp ku law fac loc lo rs pa reg ne io ss hn hq

end HD44.Six.Counts.SparseRank.Tiles
