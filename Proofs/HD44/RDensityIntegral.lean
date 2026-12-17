import HD44.RDensityMajor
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
theorem local_integral (hv : ν = W₁ ∨ ν = W₂) (hon : On θ I)
    (sp : 0 < σ) (gp : 0 < g)
    (est : FittedFaceEstimate Y q t W ν I θ s M H G A g)
    (x : Vec p) {E : Set (I → ℝ)} (me : MeasurableSet E) (sub : E ⊆ innerBall n I H) :
    IntegrableOn (tileWave Y q t s θ x ν I σ) E ∧
    ‖(∫ v in E, Uniform.Cubic.inversion Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ v) -
      ∫ v in E, tileWave Y q t s θ x ν I σ v‖ ≤ tileError Y W I θ s x σ M H G A g := by
  let f := Uniform.Cubic.inversion Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ
  let h := tileWave Y q t s θ x ν I σ
  let c := localWeight θ x σ * ballBase Y W I θ s M H G A
  have cn : 0 ≤ c := mul_nonneg ((exp_pos _).le) (ballBase_nn ..)
  have fi : IntegrableOn f E := (density_identity hv Y _ _ s x hon sp).1.integrableOn
  have m : AEStronglyMeasurable (f-h) (volume.restrict E) :=
    fi.aestronglyMeasurable.sub ((pre_meas ..).mul (radialTaylor_meas ..)).aestronglyMeasurable
  obtain ⟨ig,vol⟩ := radial_volume I (lt_min gp zero_lt_one)
  have maj := ig.const_mul c
  have b : ∀ᵐ v ∂volume.restrict E, ‖(f-h) v‖ ≤ c * exp (-min g 1*len I v^2) :=
    (ae_restrict_iff' me).mpr (Eventually.of_forall (fun _ hv => spatial_major est (sub hv) x σ))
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


def innerDensity (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ c₀ H : ℝ) :=
  (∫ v in (Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H, tileWave Y q t s θ x ν I σ v) /
    ((2*Real.pi:ℝ):ℂ)^I.card

def gapDensity (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ c₀ H : ℝ) :=
  ‖∫ v in (Uniform.Cubic.outside n I c₀)ᶜ \ innerBall n I H,
    Uniform.Cubic.inversion Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ v‖

theorem local_low (hv : ν = W₁ ∨ ν = W₂) (hon : On θ I)
    (sp : 0 < σ) (gp : 0 < g)
    (est : FittedFaceEstimate Y q t W ν I θ s M H G A g) (x : Vec p) (c₀ : ℝ) :
    ‖lowDensity Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ c₀ -
      innerDensity Y q t s θ x ν I σ c₀ H‖ ≤
    (tileError Y W I θ s x σ M H G A g + gapDensity Y q t s θ x ν I σ c₀ H) /
      (2*Real.pi)^I.card := by
  let E := (Uniform.Cubic.outside n I c₀)ᶜ
  let D := innerBall n I H
  let f := Uniform.Cubic.inversion Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ
  let h := tileWave Y q t s θ x ν I σ
  have fi : IntegrableOn f E := (density_identity hv Y _ _ s x hon sp).1.integrableOn
  have b := (local_integral hv hon sp gp est x
    (((Uniform.Cubic.outside_meas n I c₀).compl).inter (ball_meas n I H)) Set.inter_subset_right).2
  rw [lowDensity,innerDensity,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ‖(∫ v in E,f v) - (∫ v in E ∩ D,h v)‖ ≤ _
  rw [←integral_inter_add_diff (ball_meas n I H) fi,add_sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add b le_rfl)

end HD44.Six.Counts.SparseRank.Tiles
