import HD44.XCRank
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

open Steps Tilt.Jet
open Osc.Cubic.Observed (Space)
open TrialPoly (horizontal firstBudget frame Arr Coord Spec basisVec covar marking marking_nn stretched)
open TrialPoly (pulse branching costPrice branching_lb branching_exponential pulse_sum_nn)
variable {H S B : ℝ} {D : Rows p p} {x₀ : Slot p → ℝ}

variable {A' : ℝ}
def FourSheets (P : RowLaw p) (n : ℕ) [NeZero n] (q a A : ℝ) (x₀ : Slot p → ℝ) :=
  let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
  √(Dsize n p) * sheetTotal P n q a d x₀ 3 ≤ q*A
def FourRank (P : RowLaw p) (n : ℕ) (q a A : ℝ) (x₀ : Slot p → ℝ) :=
  let y := graphAt P n q a x₀
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  rankTotal P n (d.cost y 4 true) ≤ A ∧
    √(Dsize n p) * rankTotal P n (horizontal d y 3) ≤ q*A

def FourCorrection (P : RowLaw p) (n : ℕ) (q a A : ℝ) (x₀ : Slot p → ℝ) :=
  let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
  let f := correctionAt P n q a
  d.cost x₀ 4 true f ≤ A ∧
    √(Dsize n p) * (∑ i, d.cost x₀ 3 true (along (d.axis i) f)) ≤ q*A
def FourResidual (P : RowLaw p) (n : ℕ) (q a B : ℝ) (x₀ : Slot p → ℝ) :=
  let y := graphAt P n q a x₀
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  d.cost y 4 true R ≤ B ∧ √(Dsize n p) * horizontal d y 3 R ≤ q*B

theorem four_correction_of_sheets  (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D)
    (h : Tilt.Central n D q η T a) (loc : Location n p q T)
    (val : |correctionAt P n q a x₀| ≤ 1) (ha : 0 ≤ A) (org : FourSheets P n q a A x₀) :
    FourCorrection P n q a (1+T*A) x₀ := by
  let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
  have tot := (mul_le_mul_of_nonneg_left (positive_of_sheets eq h d 3)
    (sqrt_nonneg (Dsize n p))).trans org
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tq : q ≤ √(Dsize n p) * T := by
    have tp := zero_lt_one.trans_le loc.Ap
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt dp.le]
    exact loc.up.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ loc.Ap (by decide)) dp.le)
  have u : A ≤ 1+T*A := (le_mul_of_one_le_left ha loc.Ap).trans
    (le_add_of_nonneg_left zero_le_one)
  constructor
  · rw [Sheets.split d x₀ 3]
    refine add_le_add val (le_of_mul_le_mul_left ?_ (sqrt_pos.2 dp))
    rw [←mul_assoc]
    exact tot.trans (mul_le_mul_of_nonneg_right tq ha)
  · have e : positiveCost d x₀ 3 (correctionAt P n q a) =
        ∑ i,d.cost x₀ 3 true (along (d.axis i) (correctionAt P n q a)) := by
      simp [positiveCost,d,slotFrame]
    rw [e] at tot
    exact tot.trans (mul_le_mul_of_nonneg_left u loc.sp.le)

theorem four_from_parts  (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D)
    (h : Tilt.Central n D q η T a) (h' : Tilt.Central n D q η T (a-correctionAt P n q a x₀))
    (hr : FourRank P n q a A x₀) (hc : FourCorrection P n q a A' x₀) :
    FourResidual P n q a (A+A') x₀ := by
  let y := graphAt P n q a x₀
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  have yp : 0 < y.2 := by
    change 0 < shiftedLevel P n q a x₀
    rw [level_exact eq]
    exact h.gate.qp.trans h'.interior
  have sm := MinorSum.smooth (y:=y) eq h yp
  have cs : ContDiffAt ℝ ∞ (correctionAt P n q a) y.1 :=
    smooth_correction eq h (block_regular h.gate.safeX h.reg) (event_regular h.gate.safeX h.reg)
  constructor
  · have u := (MinorSum.full d y 4).bound sm cs
    rw [HorizontalOnly.cost cs] at u
    exact u.trans (add_le_add hr.1 hc.1)
  · have u := (MinorSum.first d y 3).bound sm cs
    rw [HorizontalOnly.first cs] at u
    refine (mul_le_mul_of_nonneg_left u (sqrt_nonneg _)).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add hr.2 hc.2
end HD44.Six.Counts.SparseRank.Pop
