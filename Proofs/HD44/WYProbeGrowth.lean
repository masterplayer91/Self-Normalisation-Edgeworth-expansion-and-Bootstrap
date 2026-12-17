import HD44.WYProbeGrowthScalar
import HD44.WYDecay
import HD44.WYTailDef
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

/-- All individual probe rows and ordered pairs satisfy the same
integrable majorant. The prefactor may depend on the fixed data. -/
theorem probe_decay (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (law : Laws P M κ K b ρ) (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y))
    (reg : Correction.Regular P M Y) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (size : (I.card:ℝ) ≤ Dsize n p) (q t : ℝ) :
    ∃ A : ℝ, (∀ i u, Inversion.Decay n A (wave4 Y q t I κ i u)) ∧
      (∀ i j u, Inversion.Decay n A (wave33 Y q t I κ i j u)) ∧
      (∀ i u, Inversion.Decay n A (wave22 Y q t I κ i u)) := by
  obtain ⟨C,cn,h⟩ := probe_growth Y q t ne κ
  refine ⟨waveDecay C K κ,?_,?_,?_⟩
  · intro i u x v
    exact wave_decay mn kp kn law r cl reg ne io size cn u x v (h u i i x v).1
  · intro i j u x v
    exact wave_decay mn kp kn law r cl reg ne io size cn u x v (h u i j x v).2.1
  · intro i u x v
    exact wave_decay mn kp kn law r cl reg ne io size cn u x v (h u i i x v).2.2

end HD44.Six.Counts.SparseRank.Tiles
