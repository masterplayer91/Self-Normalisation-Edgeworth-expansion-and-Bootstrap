import HD44.WZProbes
import HD44.WYProbeSum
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


theorem jet_identity_of_probes (ep : 0<η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (pr: GaussianProbes η M κ K b ρ) : GaussianJetIdentity η M κ K b ρ := by
  intro n p _ _ rs P law q loc lo Y des t pa ν hv I ne io
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  have sw := rg.cap.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have reg : Correction.Regular P M Y := ⟨mn,des,rg.small,rg.large,sw,from_design law.std mn des rg.small sw⟩
  have size := (Nat.cast_le.mpr io).trans (order_dimensions rg).2
  have cen := Tilt.fitted_central mn ep kp ku law loc lo rs des pa
  obtain ⟨a,c,d⟩ := pr n p P law Y rg des q t cen I ne io
  exact fullCorrection_eq mn kp ku.le law rg cl reg ne io size (Wild45.raw ν 4) a c d

theorem fitted_of_probes (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (pr : GaussianProbes η M κ K b ρ) : SpatialFittedBounds η M κ K b ρ :=
  fitted_of_jet_identity ep eu mn kp ku bp ru (jet_identity_of_probes ep mn kp ku pr)

end HD44.Six.Counts.SparseRank.Tiles
