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

theorem scalar_mgf (a : ℂ) :
    Integrable (fun y : ℝ => Complex.exp (a * (y:ℂ))) (gaussianReal 0 1) ∧
      (∫ y : ℝ, Complex.exp (a*(y:ℂ)) ∂gaussianReal 0 1) = Complex.exp (a^2/2) := by
  have h : (∫ y : ℝ, Complex.exp (a*(y:ℂ)) ∂gaussianReal 0 1) = Complex.exp (a^2/2) := by
    simpa [complexMGF] using complexMGF_id_gaussianReal (μ:=0) (v:=1) a
  refine ⟨?_,h⟩
  by_contra bad
  exact Complex.exp_ne_zero _ (h.symm.trans (integral_undef bad))

end HD44.Six.Counts.SparseRank.Tiles
