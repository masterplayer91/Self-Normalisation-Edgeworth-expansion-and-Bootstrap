import HD44.WZTransfer
import HD44.WZInputs
import HD44.WZPointDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}


theorem st3_mul (c : ℂ) (f : ℝ → ℂ) (h : ℝ) :
    stencil3 (fun s => c * f s) h = c * stencil3 f h := by unfold stencil3; ring

theorem st33_mul (c : ℂ) (f : ℝ → ℝ → ℂ) (h : ℝ) :
    stencil33 (fun s t => c * f s t) h = c * stencil33 f h := by
  simp only [stencil33,st3_mul]

theorem st4_mul (c : ℂ) (f : ℝ → ℂ) (h : ℝ) :
    stencil4 (fun s => c * f s) h = c * stencil4 f h := by unfold stencil4; ring

theorem st22_mul (c : ℂ) (f : ℝ → ℂ) (h : ℝ) :
    stencil22 (fun s => c * f s) h = c * stencil22 f h := by unfold stencil22; ring

theorem quot4_factor (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n)
    (h : ℝ) (u : I → Bool) (x v : I → ℝ) :
    quot4 Y q t I κ i h u x v = gaussianWave Y I κ u x v *
      stencil4 (fun s => Complex.exp (probeArg Y q t I κ i i s 0 u (x,v))) h := by
  simp only [quot4,probeWave_exp,probeArg,st4_mul]

theorem quot33_factor (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i l : Fin n)
    (h : ℝ) (u : I → Bool) (x v : I → ℝ) :
    quot33 Y q t I κ i l h u x v = gaussianWave Y I κ u x v *
      stencil33 (fun s w => Complex.exp (probeArg Y q t I κ i l s w u (x,v))) h := by
  simp only [quot33,probeWave_exp,probeArg,st33_mul]

theorem quot22_factor (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n)
    (h : ℝ) (u : I → Bool) (x v : I → ℝ) :
    quot22 Y q t I κ i h u x v = gaussianWave Y I κ u x v *
      stencil22 (fun s => Complex.exp (diagArg Y q t I κ i s u (x,v))) h := by
  simp only [quot22,diagWave,diagArg,st22_mul]

end HD44.Six.Counts.SparseRank.Tiles
