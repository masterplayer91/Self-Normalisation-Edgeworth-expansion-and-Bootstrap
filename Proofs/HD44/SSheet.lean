import HD44.SSheetTerms
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}
variable {δ L r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
variable {f g : E → ℝ} {z : E}

variable {s v : ℝ} {Y : Rows n p} {l : Fin p}
open TrialPoly (pulse)

namespace Sheet

lemma four_terms (P : RowLaw p) (q a : ℝ) (hi : I.card ≤ order n p) :
    (fun y => fourSheet P n q a y I) =
      (fun y => ∑ t, (1/24:ℝ) * (coeff P n q a I (lane4 p) t y * coord4 P n y t)) := by
  funext y
  simp only [fourSheet,truncateAt,hi,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : List.ofFn (fun i => lane4 p i (t i)) =
      [Jet.v (t 0),Jet.v (t 1),Jet.v (t 2),Jet.v (t 3)] := by rfl
  rw [coeff,co4,e]
  ring

lemma paired_terms (P : RowLaw p) (q a : ℝ) (hi : I.card ≤ order n p) :
    (fun y => pairedSheet P n q a y I) =
      (fun y => ∑ t, (1/288:ℝ) * (coeff P n q a I (lane6 p) t y * coord33 P n y t)) := by
  funext y
  simp only [pairedSheet,truncateAt,hi,if_true,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have e : List.ofFn (fun i => lane6 p i (t i)) =
      [Jet.v (t 0),Jet.v (t 1),(2:ℝ) • Jet.v (t 2),Jet.w (t 3),
        Jet.w (t 4),(2:ℝ) • Jet.w (t 5)] := by rfl
  rw [coeff,co33,e]
  ring

end Sheet

/-- Transfer marked derivative bounds for the fourth and paired third tensors
to the actual two correction sheets, at every required positive order. -/
theorem sheet_bound (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) (hc : SlotCap P n x₀) (hk : k ≤ 3) (l : Fin p) (sn : 0 ≤ s) :
    sheetCharge P n q a (slotFrame (mark l s) (mark_nn l sn)) x₀ k I ≤
      sheetPrice * (costSum P n q a I (lane4 p) x₀ l s sn + costSum P n q a I (lane6 p) x₀ l s sn) := by
  rw [sheetCharge,Sheet.four_terms P q a hi,Sheet.paired_terms P q a hi,mul_add]
  refine add_le_add ?_ ?_
  · exact Sheet.contraction eq h hi hk l sn (lane4 p) (coord4 P n) (1/24) (by rw [abs_of_pos (by positivity)]; norm_num)
      (fun _ => (smooth_add P n _).contDiffAt) (Sheet.price_four hc l sn)
  · exact Sheet.contraction eq h hi hk l sn (lane6 p) (coord33 P n) (1/288) (by rw [abs_of_pos (by positivity)]; norm_num)
      (fun _ => (smooth_add P n _).contDiffAt.mul (smooth_add P n _).contDiffAt)
      (Sheet.price_pair hc l sn)

theorem sheet_zero (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) (hc : SlotCap P n x₀) (hk : k ≤ 3) (l : Fin p) :
    sheetCharge P n q a (slotFrame (fun _ => 0) (fun _ => le_rfl)) x₀ k I ≤
      sheetPrice * (costSum P n q a I (lane4 p) x₀ l 0 le_rfl +
        costSum P n q a I (lane6 p) x₀ l 0 le_rfl) := by
  have m : mark l 0 = fun _ => 0 := by funext i; simp [mark]
  have e : slotFrame (mark l 0) (mark_nn l le_rfl) =
      slotFrame (fun _ => 0) (fun _ => le_rfl) := by simp [slotFrame,m]
  rw [←e]
  exact sheet_bound eq h hi hc hk l le_rfl

end HD44.Six.Osc.Cubic.Observed.Canon
