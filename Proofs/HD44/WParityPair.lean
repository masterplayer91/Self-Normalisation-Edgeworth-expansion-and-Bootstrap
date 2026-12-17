import HD44.WParityReflect
import HD44.RDensityIntegral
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

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


namespace Parity
variable {a : Vec p}

theorem even_density_pair {x : Vec p}
    (i : IntegrableOn (tileWave Y q t s θ x ν I σ)
      ((Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H))
    (j : IntegrableOn (tileWave Y q t (-s) θ x ν I σ)
      ((Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H)) :
    evenInnerDensity Y q t s θ x ν I σ c₀ H =
      (innerDensity Y q t s θ x ν I σ c₀ H +
       innerDensity Y q t (-s) θ x ν I σ c₀ H)/2 := by
  have e (v : I → ℝ) : prefactor I θ x σ v * evenRadialTaylor Y q t s θ ν I v =
      (tileWave Y q t s θ x ν I σ v + tileWave Y q t (-s) θ x ν I σ v)/2 := by
    unfold evenRadialTaylor tileWave
    ring
  unfold evenInnerDensity innerDensity
  simp_rw [e]
  rw [integral_div,integral_add i j]
  ring

theorem flip_inner {x : Vec p} (u : I → Bool) (ht : On θ I) :
    innerDensity Y q t (-selectSigns I u) θ x ν I σ c₀ H =
      innerDensity Y q t (selectSigns I (Parity.flip u)) θ x ν I σ c₀ H := by
  unfold innerDensity tileWave
  simp_rw [flip_radial u ht]

theorem sum_flip (F : (I → Bool) → ℝ) :
    ∑ u, F (Parity.flip u) = ∑ u, F u := by
  let e : Equiv.Perm (I → Bool) :=
    ⟨Parity.flip,Parity.flip,flip_inv,flip_inv⟩
  exact Fintype.sum_equiv e _ F (fun _ => rfl)

theorem real_half (x y : ℂ) : ((x+y)/2).re = (x.re+y.re)/2 := by
  simp [Complex.div_re]

theorem sum_pair {E : Set (I → ℝ)} {f g : (I → Bool) → (I → ℝ) → ℝ}
    (hi : ∀ u, IntegrableOn (f u) E)
    (pair : ∀ u x, g u x = (f u x + f (Parity.flip u) x)/2) :
    (∑ u, ∫ x in E, f u x) = ∑ u, ∫ x in E, g u x := by
  have one (u : I → Bool) : (∫ x in E,g u x) =
      ((∫ x in E, f u x) + (∫ x in E, f (Parity.flip u) x))/2 := by
    simp_rw [pair u]
    rw [integral_div,integral_add (hi u) (hi _)]
  simp_rw [one]
  rw [←sum_div,sum_add_distrib,sum_flip (fun u => ∫ x in E, f u x)]
  ring

theorem pair_integrable {E : Set (I → ℝ)} {f g : (I → Bool) → (I → ℝ) → ℝ}
    (hi : ∀ u, IntegrableOn (f u) E)
    (pair : ∀ u x, g u x = (f u x + f (Parity.flip u) x)/2)
    (u : I → Bool) :
    IntegrableOn (g u) E := by
  rw [funext (pair u)]
  exact ((hi u).add (hi _)).div_const _

end Parity

theorem innerDensity_reflect (Y : Rows n p) (q t : ℝ) (s θ x : Vec p)
    (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ c₀ H : ℝ) :
    innerDensity Y q t (-s) θ x ν I σ c₀ H =
      innerDensity Y q t s θ x (reflectLaw ν) I σ c₀ H := by
  unfold innerDensity tileWave
  simp_rw [radial_reflect]

end HD44.Six.Counts.SparseRank.Tiles
