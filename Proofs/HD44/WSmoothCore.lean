import HD44.RDensityIntegral
import HD44.RDensityEnergy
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
open Uniform.Cubic (On signDir len prefactor outside outside_meas pre_meas)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ q t g σ c₀ : ℝ} {ν : ProbabilityMeasure ℝ}
variable {I : Finset (Fin p)} {s θ x : Vec p}

namespace Smoothing

theorem integrable (gp : 0 < g)
    (low : ∀ v ∈ innerBall n I H, ‖radialTaylor Y q t s θ ν I v‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2 + A*I.card))
    (x : Vec p) (σ c₀ : ℝ) :
    IntegrableOn (tileWave Y q t s θ x ν I σ) ((Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H) := by
  let c := localWeight θ x σ * exp (MarkLF.quadratic Y (signDir s θ)/2 + A*I.card)
  have m : Measurable (tileWave Y q t s θ x ν I σ) :=
    (pre_meas ..).mul (radialTaylor_meas ..)
  have i := (radial_volume I gp).1.const_mul c
  refine Integrable.mono' i.integrableOn m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (((Uniform.Cubic.outside_meas n I c₀).compl).inter (ball_meas ..))] with v hv
  rw [tileWave,norm_mul]
  refine (mul_le_mul (pre_weight θ x σ v) (low v hv.2) (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  dsimp only [c]
  rw [mul_assoc,←exp_add]
  ring_nf

theorem major (cn : 0 ≤ C) (hon : On θ I) (th : Through Y I s θ x)
    {v : I → ℝ}
    (low : ‖radialTaylor Y q t s θ ν I v‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2 + A*I.card))
    (pre : ‖prefactor I θ x σ v - prefactor I θ x 0 v‖ ≤
      C^I.card * goalRate n p * exp (-(∑ j,θ j*x j))) :
    ‖tileWave Y q t s θ x ν I σ v - tileWave Y q t s θ x ν I 0 v‖ ≤
      ((C*exp A)^I.card * goalRate n p * exp (-(∑ j,θ j*x j)/2)) * exp (-g*len I v^2) := by
  have rp := goal_pos (n:=n) (p:=p)
  rw [tileWave,tileWave,←sub_mul,norm_mul]
  refine (mul_le_mul pre low (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [energy_at hon th,mul_assoc (C^I.card * goalRate n p),mul_pow]
  have eq : exp (-(∑ j,θ j*x j)) * exp ((∑ j,θ j*x j)/2 - g*len I v^2 + A*I.card) =
      exp A ^ I.card * exp (-(∑ j,θ j*x j)/2) * exp (-g*len I v^2) := by
    simp only [←exp_nat_mul,←exp_add]
    ring_nf
  rw [eq]
  ring

/-- Remove the Gaussian smoothing on the retained frequency region. The
linear tilt contributes half its energy after the saddle equation is used. -/
theorem remove (gp : 0 < g) (cn : 0 ≤ C) (hon : On θ I) (th : Through Y I s θ x)
    (low : ∀ v ∈ innerBall n I H, ‖radialTaylor Y q t s θ ν I v‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2 + A*I.card))
    (pre : ∀ v ∈ innerBall n I H, ‖prefactor I θ x σ v - prefactor I θ x 0 v‖ ≤
      C^I.card * goalRate n p * exp (-(∑ j,θ j*x j))) (c₀ : ℝ) :
    ‖innerDensity Y q t s θ x ν I σ c₀ H - innerDensity Y q t s θ x ν I 0 c₀ H‖ ≤
      (C*exp A * √(Real.pi/g) / (2*Real.pi))^I.card * goalRate n p * exp (-(∑ j,θ j*x j)/2) := by
  let E := (Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H
  let c := (C*exp A)^I.card * goalRate n p * exp (-(∑ j,θ j*x j)/2)
  have rp := goal_pos (n:=n) (p:=p)
  have cp : 0 ≤ c := by unfold c; positivity
  obtain ⟨ig,vol⟩ := radial_volume I gp
  have dom := ig.const_mul c
  have me := ((Uniform.Cubic.outside_meas n I c₀).compl).inter (ball_meas n I H)
  have bd : ∀ᵐ v ∂volume.restrict E,
      ‖tileWave Y q t s θ x ν I σ v - tileWave Y q t s θ x ν I 0 v‖ ≤ c * exp (-g*len I v^2) :=
    (ae_restrict_iff' me).mpr (Eventually.of_forall fun v hv =>
      major cn hon th (low v hv.2) (pre v hv.2))
  rw [innerDensity,innerDensity,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi),←integral_sub (integrable gp low x σ c₀)
      (integrable gp low x 0 c₀)]
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_integral_le_of_norm_le dom.integrableOn bd).trans ?_
  refine (setIntegral_le_integral dom (Eventually.of_forall fun _ =>
    mul_nonneg cp (exp_pos _).le)).trans_eq ?_
  rw [integral_const_mul,vol,mul_pow]
  unfold c
  ring

end Smoothing
end HD44.Six.Counts.SparseRank.Tiles
