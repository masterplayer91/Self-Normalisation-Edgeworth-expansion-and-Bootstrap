import HD44.RBlockPayment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open TrialPoly (frame horizontal pulse costPrice costPrice_one)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}

/-- Summation preserves the extra factor for the horizontal derivative.
The empty minor is included. -/
theorem obs_rank_sum (d : Jet.Frame (Option (Slot p)) (Space p)) (y : Space p)
    {J : Fin p → ℝ}
    (paid : (∑ k ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard k,
      obsCharge n D q t B J I) ≤ H)
    (minor : ∀ I : Finset (Fin p), I.card ≤ order n p →
      d.cost y 4 true (rankMinor P n I) ≤ obsCharge n D q t B J I ∧
      Dsize n p * horizontal d y 2 (rankMinor P n I) ≤ obsCharge n D q t B J I * q^2) :
    rankTotal P n (d.cost y 4 true) ≤ H ∧
      Dsize n p * rankTotal P n (horizontal d y 2) ≤ H * q^2 := by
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

/-- Price after summing the minor bounds at exponential base B. -/
def rankPrice (M K T κ B : ℝ) :=
  Counts.price K T (costPrice T B * fittedBase M T κ) + 1

theorem obs_rank_scale (loc : Location n p q T)
    (d : Jet.Frame (Option (Slot p)) (Space p)) (y : Space p)
    (c : rankTotal P n (d.cost y 4 true) ≤ H)
    (s : Dsize n p * rankTotal P n (horizontal d y 2) ≤ H * q^2) :
    rankTotal P n (d.cost y 3 true) ≤ H * √T ∧
      √(Dsize n p) * rankTotal P n (horizontal d y 2) ≤ q * (H * √T) := by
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
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => d.mono y _ _ _
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr dp)
    rw [←mul_assoc,Real.mul_self_sqrt dp.le]
    refine s.trans ?_
    rw [sq,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hn loc.sp.le)).trans_eq (by ring)

end HD44.Six.Osc.Cubic.Observed
