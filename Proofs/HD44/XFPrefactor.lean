import HD44.XFWeights
import HD44.XGSpatial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill GaussianPair
open Uniform.Cubic (selectSigns select_abs prefactor)
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

theorem num_quadratic (n : ℕ) [NeZero n] (P : RowLaw p) (s θ d : Vec p) :
    (n:ℂ)*quadSigma P n (numArg n (signDir s θ) (signDir s d)) =
      ((quadratic P (signDir s θ):ℂ) - quadratic P (signDir s d) +
        ((mixed P s θ d:ℂ) + mixed P s d θ)*Complex.I)/2 := by
  have h : (n:ℂ)*(mu n p:ℂ)^2 = (√(Dsize n p):ℂ)^2 := by
    norm_cast
    rw [mu_sq,sq_sqrt (zero_le_one.trans size_lb)]
  have xp : (√(Dsize n p):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (zero_lt_one.trans_le size_lb)).ne'
  rw [quadSigma,←mul_assoc,←mul_div_assoc,h]
  simp only [quadratic,mixed,Complex.ofReal_sum,←sum_sub_distrib,←sum_add_distrib,
    sum_mul,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [numArg,Uniform.Cubic.pair,Complex.ofReal_mul]
  field_simp [xp]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem prefactor_wave (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (I : Finset (Fin p)) (u : I → Bool) (x v : I → ℝ) :
    let s := selectSigns I u
    let θ := canonicalTilt P I s κ x
    prefactor I θ (extendI I x) 0 v * Complex.exp
      ((n:ℂ)*quadSigma P n (numArg n (signDir s θ) (signDir s (extendI I v)))) =
      gaussianWave P I κ u x v := by
  intro s θ
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I
    (show ∀ j ∈ I,|s j| = 1 from fun j _ => select_abs I u j) x
  have hd : On (extendI I v) I := by intro j hj; simp [extendI,hj]
  rw [num_quadratic,energy_at ht th,mixed_symm P s θ,paired hd th,
    gaussianWave,gaussEnvelope,prefactor,Uniform.Cubic.pair,
    Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1
  change _ = ((-(∑ i, θ i * extendI I x i)/2:ℝ):ℂ) +
    ((-quadratic P (signDir s (extendI I v))/2:ℝ):ℂ)
  push_cast
  ring

namespace Annulus
end Annulus
end HD44.Six.Counts.SparseRank.Pop
