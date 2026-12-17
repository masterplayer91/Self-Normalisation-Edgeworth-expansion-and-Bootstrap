import HD44.WZQuotFactors
import HD44.WZQuotLimit
import HD44.WZPoint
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


open GaussianPair

theorem fitted_probe_limits (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (cen : Tilt.Central n (trim Y) q η T t) :
    ProbeLimits Y q t I κ := by
  refine ⟨fun i => ?_, fun i l => ?_,fun i => ?_⟩
  · apply Tendsto.congr' (transfer4 mn kp law rg cl io ne cen i)
    refine quot_limit mn kp law rg cl io ne (quot4 Y q t I κ i) (wave4 Y q t I κ i)
      (fun u h y => stencil4 (fun s => Complex.exp (probeArg Y q t I κ i i s 0 u y)) h)
      (probeScalar4 Y q t I κ i) (quot4_cont Y q t I κ i) (quot4_factor Y q t I κ i)
      (wave4_scalar Y q t I κ i) ?_ (point4 cen I κ i) (boundAt (trim Y) q t)
    intro u
    apply Envelope.tame4 (fun s y => probeArg Y q t I κ i i s 0 u y)
    intro s
    simpa only [zero_mul] using probe_small kp cen I u i i s 0
  · apply Tendsto.congr' (transfer33 mn kp law rg cl io ne cen i l)
    exact quot_limit mn kp law rg cl io ne (quot33 Y q t I κ i l) (wave33 Y q t I κ i l)
      (fun u h y => stencil33 (fun s w => Complex.exp (probeArg Y q t I κ i l s w u y)) h)
      (probeScalar33 Y q t I κ i l) (quot33_cont Y q t I κ i l) (quot33_factor Y q t I κ i l)
      (wave33_scalar Y q t I κ i l) (fun u =>
        Envelope.tame33 (fun s w y => probeArg Y q t I κ i l s w u y)
          (probe_small kp cen I u i l)) (point33 cen I κ i l) (boundAt (trim Y) q t)
  · apply Tendsto.congr' (transfer22 mn kp law rg cl io ne cen i)
    exact quot_limit mn kp law rg cl io ne (quot22 Y q t I κ i) (wave22 Y q t I κ i)
      (fun u h y => stencil22 (fun s => Complex.exp (diagArg Y q t I κ i s u y)) h)
      (probeScalar22 Y q t I κ i) (quot22_cont Y q t I κ i) (quot22_factor Y q t I κ i)
      (wave22_scalar Y q t I κ i) (fun u =>
        Envelope.tame22 (fun s y => diagArg Y q t I κ i s u y) (diag_small kp cen I u i))
      (point22 cen I κ i) (boundAt (trim Y) q t)

theorem gaussian_probes (mn : 0 ≤ M) (kp : 0 < κ) (η K b ρ : ℝ) :
    GaussianProbes η M κ K b ρ := by
  intro n p _ _ P law Y rg des q t cen I ne io
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  exact (probes_iff cen io).mpr (fitted_probe_limits mn kp law rg cl io ne cen)

end HD44.Six.Counts.SparseRank.Tiles
