import HD44.XCParts
import HD44.XCPrice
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

open Canon
variable {Q : ℝ}
theorem four_sheets (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (hb : 1 ≤ B) (qn : 0 ≤ Q)
    (hf : SheetFinal η T (4/κ) B (Counts.price K T (Jet.Frame.tenPrice B*fittedBase M T κ)+1) Q)
    (cl : withinChart P n M (gram D)) (h : Tilt.Central n D q η T a)
    (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (cap : Canon.SlotCap P n x₀) :
    FourSheets P n q a (Q*(Counts.price K T (Jet.Frame.tenPrice B*fittedBase M T κ)+1)) x₀ := by
  have bn := zero_le_one.trans (Jet.Frame.tenPrice_one hb)
  have nl := TrialPoly.chart_lower law.std reg cl
  have lift := fun J hj => controlled_chart mn kp law reg cl (I:=J) hj
  have paid := obs_payment_zero mn kp ku law fac loc reg cl h bn
  unfold FourSheets
  dsimp only
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left paid (mul_nonneg loc.sp.le qn))
  simp only [sheetTotal,mul_sum]
  refine sum_le_sum fun k hk => sum_le_sum fun I hi => ?_
  have lim := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [←pulse_zero (0:Fin p)] at paid
  have e := hf eq h loc nl lift cap 0 (le_refl 0) paid (le_refl 3) lim
  rw [slotFrame_zero,pulse_zero] at e
  exact e

theorem four_horizontal  (std : standardRows P) (loc : Location n p q T)
    (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (cl : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2)
    (h : Tilt.Central n D q η T a) (h' : Tilt.Central n D q η T (a-correctionAt P n q a x₀))
    (org : FourResidual P n q a B x₀) : ∀ (j : Fin p) (k : ℕ), k ≤ 3 →
    √(Dsize n p) * (∑ t,|TrialPoly.entryD (movingFace P n q a j) x₀ (k+1) t|) ≤
      priceFirst (Winner.inverseCost η T) B (diagonalPrice η T) T := by
  let y := graphAt P n q a x₀
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  have ip := (Winner.inv_pos h.gate.ep h.gate.tp).le
  have bn : 0 ≤ B := (d.pos y 4 true R).trans org.1
  intro j k hk
  have hc := (d.increase y (show k+1 ≤ 4 by omega) true R).trans org.1
  have first := horizontal_first eq h h' j k hc
  obtain ⟨g,u⟩ := observed_output std loc eq cl small h' j (fun _ => 0)
    (fun _ => le_rfl) (by norm_num) k (by omega)
  exact (mul_le_mul_of_nonneg_left ((horizontal_bound eq h h' j k).trans first) (sqrt_nonneg _)).trans
    (budget_scaled loc hk ip bn le_rfl org.2 g u)
end HD44.Six.Counts.SparseRank.Pop
