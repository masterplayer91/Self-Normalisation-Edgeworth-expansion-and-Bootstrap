import HD44.RBlockPaymentChart
import HD44.RBlockObsRaw
import HD44.RBlockCostsObserved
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
variable {δ L r : ℝ}

theorem obs_rank (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T t)
    (eq : scatter P n x₀ = gram D) (bp : 1 ≤ B)
    (ba : costPrice T B * fittedBase M T κ ≤ A) (ap : 1 ≤ A)
    (we : W.w = Counts.SparseRank.invoice F q A)
    (jets : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p → MinorWords n D q t I B)
    (r : Fin p) (ha : 0 ≤ a) (hw : a * W.w r ≤ 1) :
    let y := (x₀,cut n D q t)
    let d := frame q (mark r a) (mark_nn r ha)
    rankTotal P n (d.cost y 4 true) ≤ rankPrice M K T κ B ∧
      Dsize n p * rankTotal P n (horizontal d y 2) ≤ rankPrice M K T κ B * q^2 := by
  have paid := obs_payment mn kp ku law fac loc reg cl h
    (zero_le_one.trans (costPrice_one loc.Ap bp)) ba ap we r ha hw
  exact obs_rank_sum _ _ paid fun I hi =>
    observed_minor eq h loc bp hi (fun ne => jets I ne hi) r ha

theorem obs_rank_zero (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T t)
    (eq : scatter P n x₀ = gram D) (bp : 1 ≤ B)
    (jets : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p → MinorWords n D q t I B) :
    let y := (x₀,cut n D q t)
    let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
    rankTotal P n (d.cost y 4 true) ≤ rankPrice M K T κ B ∧
      Dsize n p * rankTotal P n (horizontal d y 2) ≤ rankPrice M K T κ B * q^2 := by
  have paid := obs_payment_zero mn kp ku law fac loc reg cl h
    (zero_le_one.trans (costPrice_one loc.Ap bp))
  exact obs_rank_sum _ _ paid fun I hi =>
    observed_minor_zero eq h loc bp hi (fun ne => jets I ne hi)

/-- The observed rank contribution at both the origin and every point of
the interpolation line, including the probability correction in the cutoff. -/
theorem observed_ranks (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η r K) (rp : 0 < r)
    (rs : goalRate n p < relativeWindow η M K T κ L r)
    (ac : a ∈ Set.Icc η (1-η))
    (lp : 1 ≤ L) (rel : RelativeCosts P n M q a L)
    (ba : TrialPoly.uniformPrice η T κ * fittedBase M T κ ≤ A)
    (ap : 1 ≤ A) (we : W.w = Counts.SparseRank.invoice F q A) :
    OriginRank P n q a (TrialPoly.outerPrice η M K T κ * √T) ∧
      LineRank P n M q a δ W (TrialPoly.outerPrice η M K T κ) := by
  have bp := TrialPoly.wordPrice_one η T (4/κ)
  apply observed_ranks_of_charts mn ep kp ku law loc pos rp rs ac lp rel
  · intro D t reg cl h eq
    exact obs_rank_zero mn kp ku law fac loc reg cl h eq bp
      (TrialPoly.observed_words mn kp law loc reg cl h)
  · intro D x t reg cl h eq k v vn hw
    exact (obs_rank mn kp ku law fac loc reg cl h eq bp ba ap we
      (TrialPoly.observed_words mn kp law loc reg cl h) k vn hw).1

end HD44.Six.Osc.Cubic.Observed
