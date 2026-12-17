import HD44.WInnerCompact
import HD44.WInnerJoint
import HD44.WInnerTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

variable {Θ : (I → ℝ) → Vec p}

theorem tileWave_integrable (Y : Rows n p) (q t : ℝ) (s θ : Vec p)
    (x : I → ℝ) (hv : ν = W₁ ∨ ν = W₂) (σ c₀ H : ℝ) :
    IntegrableOn (tileWave Y q t s θ (extendI I x) ν I σ)
      ((Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H) := by
  have m : Measurable (tileWave Y q t s θ (extendI I x) ν I σ) :=
    (Uniform.Cubic.pre_meas ..).mul (radialTaylor_meas ..)
  let R := len I x
  have hx : x ∈ innerBall n I R := by
    rcases I.eq_empty_or_nonempty with he|ne
    · have zl : len I x = 0 := by simp [len,extendI,he]
      simp [innerBall,R,zl]
    · have ku : (1 : ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
      have rn : 0 ≤ R := sqrt_nonneg _
      have h := le_mul_of_one_le_right rn (one_le_sqrt.mpr ku)
      exact h.trans (le_mul_of_one_le_right (rn.trans h) (one_le_sqrt.mpr size_lb))
  obtain ⟨B,b⟩ := Inner.wave_bound Y q t s (Θ:=fun _ : I → ℝ => θ)
    continuous_const hv σ H R
  have i : IntegrableOn (fun _ => B) (innerBall n I H) :=
    integrableOn_const.mpr (.inr (Inner.compact_ball n I H).measure_lt_top)
  have ii : IntegrableOn (tileWave Y q t s θ (extendI I x) ν I σ) (innerBall n I H) :=
    Integrable.mono' i m.aestronglyMeasurable
      ((ae_restrict_iff' (ball_meas ..)).mpr (Eventually.of_forall (b x hx)))
  exact ii.mono_set Set.inter_subset_right

/-- Spatial integration on the entire central ball, allowing an arbitrary
continuous choice of the tilt as a function of the spatial point. -/
theorem innerDensity_integrable (Y : Rows n p) (q t : ℝ) (s : Vec p)
    (ct : Continuous Θ) (hv : ν = W₁ ∨ ν = W₂) (σ c₀ H R : ℝ) :
    IntegrableOn (fun x => innerDensity Y q t s (Θ x) (extendI I x) ν I σ c₀ H)
      (innerBall n I R) := by
  let E := (Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H
  have fin : volume E < ⊤ := (measure_mono (Set.inter_subset_right (s:=_)
    (t:=innerBall n I H))).trans_lt (Inner.compact_ball n I H).measure_lt_top
  obtain ⟨B,b⟩ := Inner.wave_bound Y q t s ct hv σ H R
  have i : IntegrableOn (fun _ => B * volume.real E / ‖((2*Real.pi:ℝ):ℂ)^I.card‖)
      (innerBall n I R) :=
    integrableOn_const.mpr (.inr (Inner.compact_ball n I R).measure_lt_top)
  refine Integrable.mono' i (innerDensity_meas Y q t s ct.measurable ν σ c₀ H).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (ball_meas ..)] with x hx
  rw [innerDensity,norm_div]
  exact div_le_div_of_nonneg_right
    (norm_setIntegral_le_of_norm_le_const fin (fun v hv => b x hx v hv.2)) (norm_nonneg _)

end HD44.Six.Counts.SparseRank.Tiles
