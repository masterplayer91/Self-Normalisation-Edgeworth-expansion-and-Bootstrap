import HD44.WXEnvelopeEntry
import HD44.WXEnvelopeDir
import HD44.WXColumn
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

def rowPrice (M L H : ℝ) := rowFactor L H * max 1 (columnPrice M)

theorem rowPrice_one (M L H : ℝ) : 1 ≤ rowPrice M L H :=
  one_le_mul_of_one_le_of_one_le (rowFactor_one L H) (le_max_left _ _)

/-- One envelope works for the linear transform and for every simultaneous
complex perturbation of the marked quadratic entries. The power estimates
include each repeated marked column. -/
theorem row_envelope (reg : Correction.Regular P M Y) (ne : I.Nonempty)
    (ln : 0 ≤ L) (hn : 0 ≤ H) (ht : On θ I)
    (tp : ∑ r, θ r^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ss : ∀ r, |s r| = 1)
    (hv : v ∈ innerBall n I H) (j : ι → Coord p) (hj : Fintype.card ι < 4)
    (W : Weights p D) :
    ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 4*‖amp Y I s θ v i‖ ≤ u i) ∧
      (∀ z : Fin (markList Y j).length → ℂ, (∀ l, ‖z l‖ ≤ 1) →
        ∀ i, 17*‖(∑ l, z l • (markList Y j).get l) i‖ ≤ u i^2) ∧
      (∑ i, u i^3)^4 ≤ rowPrice M L H ^ I.card * (colSum Y W I + MarkLF.labelFee Y j) ∧
      (∑ i, u i^6) ≤ rowPrice M L H ^ I.card * (colSum Y W I + MarkLF.labelFee Y j) ∧
      (∑ i, u i^3) ≤ rowPrice M L H ^ I.card := by
  have mn := reg.mn
  have bp := columnPrice_one mn
  have bn := zero_le_one.trans bp
  have cn := add_nonneg (colSum_nn Y W I) (MarkLF.fee_nn Y j)
  refine ⟨rowEnvelope Y I j L H,rowEnvelope_pos ne ln hn Y j,
    row_amp ne ln hn ht tp ss hv Y j,row_marks ne ln hn Y j hj,?_⟩
  rw [rowPrice,max_eq_right bp]
  refine ⟨?_,?_,?_⟩
  · exact row_master ne ln hn hj (by decide : 3 ≤ 6) (by decide : 4 ≤ 4)
      bp cn (row_entry_fee Y I j W bn (const_cubic n p mn) (row_cubic mn reg))
  · have h := row_entry_fee Y I j W (e:=6) (d:=1) bn
      (by rw [pow_one];exact const_six n p mn)
      (fun r => by rw [pow_one];exact row_six mn reg r)
    simpa only [pow_one] using row_master ne ln hn hj (by decide : 6 ≤ 6)
      (by decide : 1 ≤ 4) bp cn h
  · have h (r : RowIdx I ι) : (∑ i, rowEntry Y I j r i ^ 3)^1 ≤ columnPrice M * 1 := by
      rw [pow_one,mul_one]
      rcases r with _ | r | b | b
      · exact const_cap n p mn reg.rs
      · exact row_cap mn reg r
      · exact row_cap mn reg (j b).1
      · exact row_cap mn reg (j b).2
    simpa only [pow_one,mul_one] using row_master ne ln hn hj (by decide : 3 ≤ 6)
      (by decide : 1 ≤ 4) bp zero_le_one h

end HD44.Six.Counts.SparseRank.Tiles
