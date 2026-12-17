import HD44.WZProbes
import HD44.WZTransferNodes
import HD44.WZTameStencil
import HD44.WZSlack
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


/-- The constants in dominated convergence can depend on the fixed
design. There is no loss of uniformity in the identity it proves. -/
theorem quot_limit (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty)
    (f : ℝ → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (F : (I → Bool) → ℝ → (I → ℝ) × (I → ℝ) → ℂ)
    (G : (I → Bool) → (I → ℝ) × (I → ℝ) → ℂ)
    (cf : ∀ h u, Continuous (Function.uncurry (f h u)))
    (ef : ∀ h u x v, f h u x v = gaussianWave Y I κ u x v * F u h (x,v))
    (eg : ∀ u x v, g u x v = gaussianWave Y I κ u x v * G u (x,v))
    (tm : ∀ u, Envelope.Tame (rad I) (F u))
    (pt : ∀ u y, Tendsto (fun h => F u h y) (𝓝[≠] (0:ℝ)) (𝓝 (G u y)))
    (z : Vec p) :
    Tendsto (fun j => fullMass I z (f (mesh j))) atTop (𝓝 (fullMass I z g)) := by
  have lim := StencilMass.mesh_tends
  refine mass_limit n (fun j => f (mesh j)) g
    (Eventually.of_forall fun _ u => (cf _ u).measurable) ?_ ?_ z
  · obtain ⟨ε,ep,slack⟩ := gaussian_slack mn kp law rg cl io ne
    choose C cn bd using fun u => (tm u).major (pt u) ep
    obtain ⟨A,ba⟩ := slack (∑ u, C u)
    refine ⟨A,?_⟩
    filter_upwards [lim.eventually (eventually_all.mpr bd)] with h bh
    intro u
    rw [show f (mesh h) u = (fun x v => gaussianWave Y I κ u x v * F u (mesh h) (x,v)) from
      funext fun x => funext (ef (mesh h) u x)]
    refine ba u (fun x v => F u (mesh h) (x,v)) ?_
    intro x v
    exact (bh u (x,v)).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun i _ => cn i) (mem_univ u)) (exp_pos _).le)
  · intro u x v
    simp only [ef,eg]
    exact ((pt u (x,v)).comp lim).const_mul _

end HD44.Six.Counts.SparseRank.Tiles
