import HD44.XCMoments
import HD44.XCProbes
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

open Window Osc Osc.Cubic
open Tilt.Jet (mon4 mon6 Tuple coef4 coef33)

theorem pop_scatter (fac : Factor P F) (n : ℕ) [NeZero n] :
    Osc.Cubic.Observed.scatter P n (-covDelta P n) = gram (√(n:ℝ) • rowsOf F) := by
  funext i j
  rw [gram_scale,sq_sqrt (Nat.cast_nonneg n),show gram (rowsOf F) i j = correl P i j from fac i j]
  simp [Osc.Cubic.Observed.scatter,addCenter,covDelta,isCov]

theorem fourth_population (fac : Factor P F)
    (h : Tilt.Central n (√(n:ℝ) • rowsOf F) q η T a) (I : Finset (Fin p)) :
    fourSheet P n q a (-covDelta P n) I = (n:ℝ) *
      ∫ x, fourth n q a (rowsOf F) (popDirection n x) I ∂(P:Measure (Vec p)) := by
  simp only [fourSheet,pop_scatter fac,fourth_scaled,h.fourth_eq,truncateAt]
  by_cases hi : I.card ≤ order n p
  · simp only [hi,if_true,Jet.fourth_tensor h hi]
    rw [integral_finset_sum _ (fun t _ => (fourth_moment P n t).1.const_mul _),mul_sum]
    apply sum_congr rfl; intro t _
    rw [Osc.Cubic.Observed.co4,response_gram,(fourth_moment P n t).2,integral_const_mul,coef4]
    ring
  simp [hi]

theorem paired_population (fac : Factor P F)
    (h : Tilt.Central n (√(n:ℝ) • rowsOf F) q η T a) (I : Finset (Fin p)) :
    let μ := (P:Measure (Vec p))
    pairedSheet P n q a (-covDelta P n) I = ((n:ℝ)^2/2) *
      ∫ z, pairedThird n q a (rowsOf F) (popDirection n z.1) (popDirection n z.2) I
        ∂(μ.prod μ) := by
  simp only [pairedSheet,pop_scatter fac,paired_scaled,h.paired_eq,truncateAt]
  by_cases hi : I.card ≤ order n p
  · simp only [hi,if_true,Jet.paired_tensor h hi]
    rw [integral_finset_sum _ (fun t _ => (paired_moment P n t).1.const_mul _),mul_sum,mul_sum]
    apply sum_congr rfl; intro t _
    rw [Osc.Cubic.Observed.co33,response_gram,(paired_moment P n t).2,integral_const_mul,coef33]
    ring
  simp [hi]

theorem correction_population (fac : Factor P F)
    (h : Tilt.Central n (√(n:ℝ) • rowsOf F) q η T a) :
    correctionAt P n q a (-covDelta P n) = tally n (popJet P n F q a) := by
  rw [correctionAt,←tally_add]
  congr 1
  funext I
  rw [fourth_population fac h,paired_population fac h]
  rfl

theorem moving_population (std : standardRows P) (fac : Factor P F)
    (h : Tilt.Central n (√(n:ℝ) • rowsOf F) q η T a) (j : Fin p) :
    movingFace P n q a j (-covDelta P n) =
      cut n (rowsOf F) q (a - tally n (popJet P n F q a)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [movingFace,pop_scatter fac,correction_population fac h,level_gram,cut_scaled n
    (sqrt_pos.mpr np),gram_scale,sqrt_mul (sq_nonneg _),sqrt_sq (sqrt_nonneg _),
    ←norm_gram,unit_population std fac,mul_one,div_self (sqrt_pos.mpr np).ne',one_mul]

end HD44.Six.Counts.SparseRank.Pop
