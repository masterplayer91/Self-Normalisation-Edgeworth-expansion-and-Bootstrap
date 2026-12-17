import HD44.RLevelFaceIntegral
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

open Uniform.Cubic (selectSigns absoluteLow Tilts)

theorem signed_inner (hv : ν = W₁ ∨ ν = W₂) (hon : On θ I)
    (hp : ∀ j ∈ I,1 ≤ θ j) (sp : 0 < σ) (gp : 0 < g)
    (est : FittedFaceEstimate Y q t W ν I θ s M H G A g) (x : Vec p) (c₀ : ℝ) :
    |signedLow Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ c₀ -
      innerLow Y q t s θ x ν I σ c₀ H| ≤
    (ballError Y W I θ s x σ M H G A g + ringError Y q t s θ x ν I σ c₀ H) /
      (2*Real.pi)^I.card := by
  let E := (Uniform.Cubic.outside n I c₀)ᶜ
  let D := innerBall n I H
  let f := signedTransform Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ
  let h := centeredWave Y q t s θ x ν I σ
  have fi : IntegrableOn f E := (signed_exchange hv hon hp sp Y _ _ s x).1.integrableOn
  have b := (ball_integral hv hon hp sp gp est x
    (((Uniform.Cubic.outside_meas n I c₀).compl).inter (ball_meas n I H))
    Set.inter_subset_right).2
  change |(∫ v in E,f v).re / _ - (∫ v in E ∩ D,h v).re / _| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2*Real.pi)^I.card),
    ← Complex.sub_re]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [←integral_inter_add_diff (ball_meas n I H) fi,add_sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add b le_rfl)

def innerSum (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (θ : (I → Bool) → Vec p)
    (x : Vec p) (ν : ProbabilityMeasure ℝ) (σ c₀ H : ℝ) :=
  ∑ b : I → Bool, innerLow Y q t (selectSigns I b) (θ b) x ν I σ c₀ H

def innerError (Y : Rows n p) (q t : ℝ) (W : Weights p C) (I : Finset (Fin p))
    (θ : (I → Bool) → Vec p) (x : Vec p) (ν : ProbabilityMeasure ℝ)
    (σ c₀ M H G A g : ℝ) :=
  ∑ b : I → Bool, (ballError Y W I (θ b) (selectSigns I b) x σ M H G A g +
    ringError Y q t (selectSigns I b) (θ b) x ν I σ c₀ H) / (2*Real.pi)^I.card

theorem absolute_inner {θ : (I → Bool) → Vec p}
    (hv : ν = W₁ ∨ ν = W₂) (ht : Tilts n I L θ) (sp : 0 < σ) (gp : 0 < g)
    (est : ∀ b,FittedFaceEstimate Y q t W ν I (θ b) (selectSigns I b) M H G A g)
    (x : Vec p) (c₀ : ℝ) :
    |absoluteLow Y (labels p) (coefficients n (chart Y q t)) θ x ν σ c₀ -
      innerSum Y q t I θ x ν σ c₀ H| ≤ innerError Y q t W I θ x ν σ c₀ M H G A g := by
  rw [absoluteLow,innerSum,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ =>
    signed_inner hv (ht b).1 (ht b).2.1 sp gp (est b) x c₀)

end HD44.Six.Counts.SparseRank.TrialPoly
