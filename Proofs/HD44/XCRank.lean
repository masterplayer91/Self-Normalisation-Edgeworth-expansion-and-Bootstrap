import HD44.XCFourth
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

open TrialPoly (costPrice_one)
theorem rank4_sum (d : Jet.Frame (Option (Slot p)) (Osc.Cubic.Observed.Space p)) (y : Osc.Cubic.Observed.Space p)
    {J : Fin p → ℝ}
    (paid : (∑ k ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard k,
      obsCharge n D q t B J I) ≤ H)
    (minor : ∀ I : Finset (Fin p), I.card ≤ order n p →
      d.cost y 4 true (rankMinor P n I) ≤ obsCharge n D q t B J I ∧
      Dsize n p * horizontal d y 3 (rankMinor P n I) ≤ obsCharge n D q t B J I * q^2) :
    rankTotal P n (d.cost y 4 true) ≤ H ∧
      Dsize n p * rankTotal P n (horizontal d y 3) ≤ H * q^2 := by
  constructor
  · refine le_trans ?_ paid
    refine sum_le_sum fun k hk => sum_le_sum fun I hi => ?_
    exact (minor I ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hk)))).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right paid (sq_nonneg q))
    simp only [rankTotal,mul_sum,sum_mul]
    refine sum_le_sum fun k hk => sum_le_sum fun I hi => ?_
    exact (minor I ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hk)))).2

theorem rank4_scale (loc : Location n p q T)
    (d : Jet.Frame (Option (Slot p)) (Osc.Cubic.Observed.Space p)) (y : Osc.Cubic.Observed.Space p)
    (c : rankTotal P n (d.cost y 4 true) ≤ H)
    (s : Dsize n p * rankTotal P n (horizontal d y 3) ≤ H * q^2) :
    rankTotal P n (d.cost y 4 true) ≤ H * √T ∧
      √(Dsize n p) * rankTotal P n (horizontal d y 3) ≤ q * (H * √T) := by
  have hn : 0 ≤ H := le_trans (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => d.pos y _ _ _) c
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have tn := zero_le_one.trans loc.Ap
  have hq : q ≤ √T * √(Dsize n p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt tn,sq_sqrt dp.le]
    exact loc.up
  constructor
  · have t : 1 ≤ √T := by simpa using Real.sqrt_le_sqrt loc.Ap
    refine le_trans ?_ (c.trans (le_mul_of_one_le_right hn t))
    exact le_rfl
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr dp)
    rw [←mul_assoc,Real.mul_self_sqrt dp.le]
    refine s.trans ?_
    rw [sq,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hn loc.sp.le)).trans_eq (by ring)

theorem rank4_zero (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Tilt.Central n D q η T t)
    (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (bp : 1 ≤ B)
    (jets : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p → MinorWords n D q t I B) :
    let y := (x₀,cut n D q t)
    let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
    rankTotal P n (d.cost y 4 true) ≤ rankPrice M K T κ B ∧
      Dsize n p * rankTotal P n (horizontal d y 3) ≤ rankPrice M K T κ B * q^2 := by
  have paid := obs_payment_zero mn kp ku law fac loc reg cl h
    (zero_le_one.trans (costPrice_one loc.Ap bp))
  exact rank4_sum _ _ paid fun I hi =>
    minor_four_zero eq h loc bp hi (fun ne => jets I ne hi)
end HD44.Six.Counts.SparseRank.Pop
