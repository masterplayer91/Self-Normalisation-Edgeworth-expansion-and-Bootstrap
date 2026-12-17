import HD44.WXEnvelopePrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

theorem row_entry_fee (Y : Rows n p) (I : Finset (Fin p)) (j : ι → Coord p)
    (W : Weights p D) {e d : ℕ} (bn : 0 ≤ B)
    (mu0 : (∑ _ : Fin n, mu n p ^ e)^d ≤ B * goalRate n p)
    (col : ∀ r, (∑ i, (mu n p * |trim Y i r|) ^ e)^d ≤ B * columnCost Y r)
    (r : RowIdx I ι) :
    (∑ i, rowEntry Y I j r i ^ e)^d ≤ B * (colSum Y W I + MarkLF.labelFee Y j) := by
  have en (a : ι) : 0 ≤ columnCost Y (j a).1 + columnCost Y (j a).2 :=
    add_nonneg (cc_nn _ _) (cc_nn _ _)
  have h (a : ι) : columnCost Y (j a).1 + columnCost Y (j a).2 ≤
      colSum Y W I + MarkLF.labelFee Y j :=
    (single_le_sum (f:=fun b => columnCost Y (j b).1 + columnCost Y (j b).2)
      (fun b _ => en b) (mem_univ a)).trans (le_add_of_nonneg_left (colSum_nn Y W I))
  rcases r with _ | r | a | a
  · refine mu0.trans (mul_le_mul_of_nonneg_left ?_ bn)
    rw [colSum,price_id]
    exact ((le_add_of_nonneg_right (sum_nonneg fun u _ => mul_nonneg (W.nn u)
      (cc_nn Y u))).trans (le_add_of_nonneg_right (sum_nonneg fun u _ => cc_nn Y u))).trans
      (le_add_of_nonneg_right (MarkLF.fee_nn Y j))
  · refine (col r).trans (mul_le_mul_of_nonneg_left ?_ bn)
    exact ((single_le_sum (f:=columnCost Y) (fun u _ => cc_nn Y u) r.2).trans
      (le_add_of_nonneg_left (budget_pos (n:=n) le_rfl W Y).le)).trans
      (le_add_of_nonneg_right (MarkLF.fee_nn Y j))
  · exact (col _).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (cc_nn _ _)).trans (h a)) bn)
  · exact (col _).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (cc_nn _ _)).trans (h a)) bn)

end HD44.Six.Counts.SparseRank.Tiles
