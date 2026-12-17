import HD44.RLevelFaceMajor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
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

/-- Integrate the marked low-frequency remainder over any measurable subset
of the Gaussian ball. The resulting factor is exponential in the active
dimension and independent of the ambient dimension. -/
theorem ball_integral (hv : ν = W₁ ∨ ν = W₂) (hon : On θ I)
    (hp : ∀ j ∈ I,1 ≤ θ j) (sp : 0 < σ) (gp : 0 < g)
    (est : FittedFaceEstimate Y q t W ν I θ s M H G A g)
    (x : Vec p) {E : Set (I → ℝ)} (me : MeasurableSet E) (sub : E ⊆ innerBall n I H) :
    IntegrableOn (centeredWave Y q t s θ x ν I σ) E ∧
    ‖(∫ v in E, signedTransform Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ v) -
      ∫ v in E, centeredWave Y q t s θ x ν I σ v‖ ≤ ballError Y W I θ s x σ M H G A g := by
  let f := signedTransform Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ
  let h := centeredWave Y q t s θ x ν I σ
  let c := tiltPrice I θ x σ * ballBase Y W I θ s M H G A
  have cn : 0 ≤ c := mul_nonneg (tiltPrice_nn hp _ _) (ballBase_nn ..)
  have fi : IntegrableOn f E := (signed_exchange hv hon hp sp Y _ _ s x).1.integrableOn
  have m : AEStronglyMeasurable (f-h) (volume.restrict E) :=
    fi.aestronglyMeasurable.sub (centeredWave_meas ..).aestronglyMeasurable
  obtain ⟨ig,vol⟩ := radial_volume I (lt_min gp zero_lt_one)
  have maj := ig.const_mul c
  have b : ∀ᵐ v ∂volume.restrict E, ‖(f-h) v‖ ≤ c * exp (-min g 1*len I v^2) :=
    (ae_restrict_iff' me).mpr (Eventually.of_forall (fun _ hv => ball_major hp est (sub hv) x σ))
  have ij : IntegrableOn (f-h) E := Integrable.mono' maj.integrableOn m b
  have hi : IntegrableOn h E := by simpa only [sub_sub_cancel] using fi.sub ij
  refine ⟨hi,?_⟩
  change ‖(∫ v in E, f v) - ∫ v in E, h v‖ ≤ _
  rw [←integral_sub fi hi]
  refine (norm_integral_le_of_norm_le maj.integrableOn b).trans ?_
  refine (setIntegral_le_integral maj (Eventually.of_forall fun v =>
    mul_nonneg cn (exp_pos _).le)).trans ?_
  rw [integral_const_mul,vol]
  exact le_rfl

def innerLow (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ c₀ H : ℝ) :=
  (∫ v in (Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H,
    centeredWave Y q t s θ x ν I σ v).re / (2*Real.pi)^I.card

def ringError (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ c₀ H : ℝ) :=
  ‖∫ v in (Uniform.Cubic.outside n I c₀)ᶜ \ innerBall n I H,
    signedTransform Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ v‖

end HD44.Six.Counts.SparseRank.TrialPoly
