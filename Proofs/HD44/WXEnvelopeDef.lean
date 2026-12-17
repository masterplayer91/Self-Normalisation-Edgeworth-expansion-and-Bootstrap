import HD44.WXDef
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

def rowEnvelope (Y : Rows n p) (I : Finset (Fin p)) (j : ι → Coord p) (L H : ℝ) (i : Fin n) :=
  (100*(L+1+H)*(I.card:ℝ)) *
    (mu n p + (∑ r ∈ I, mu n p * |trim Y i r|) +
      (∑ b, mu n p * |trim Y i (j b).1|) + (∑ b, mu n p * |trim Y i (j b).2|))

theorem rowEnvelope_pos (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (Y : Rows n p) (j : ι → Coord p) (i : Fin n) : 0 < rowEnvelope Y I j L H i := by
  have ip : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have mp := mu_pos (n:=n) (p:=p)
  unfold rowEnvelope
  positivity

end HD44.Six.Counts.SparseRank.Tiles
