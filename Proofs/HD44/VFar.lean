import HD44.VFarScale
import HD44.VCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On dir_l1_general outside outside_meas band band_meas prefactor
  pre_meas pre_norm scaleB heightB far_norm gau_integral blur_lower width_cutoff smoothing)
open Counts.SparseRank (order blurWidth blockExponent)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {L G N T J κ c₀ q : ℝ} {I : Finset (Fin p)}
variable {s x θ : Vec p}

variable {Y : Correction.Faces n p} {a : Vec p} {D : Set (Rows n p)}

/-- Past the upper frequency cutoff, the smoothing factor alone pays
for the full volume after the uniform transform envelope is applied. -/
theorem far_integral (loc : Location n p q T) (ku : 1 ≤ (I.card:ℝ)) (jp : 1 ≤ J)
    (sp : 0 < scaleB n p I.card J q) (su : scaleB n p I.card J q ≤ 1)
    (tx : 0 ≤ ∑ j,θ j*x j) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (pay : 4*(L+N+G+(2*√Real.pi+2)) ≤ J)
    (cut : J*T ≤ Dsize n p) (c₀ : ℝ)
    (meas : Measurable (transform P Y a D s θ I))
    (env : ∀ v : I → ℝ, ‖transform P Y a D s θ I v‖ ≤ exp (N*((I.card:ℝ)*Dsize n p))) :
    let f := inversion P Y a D s θ x I (scaleB n p I.card J q)
    let E := outside n I c₀ \ band n I c₀ (J*T)
    IntegrableOn f E ∧ ‖∫ v in E, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  refine gau_integral sp (blur_lower loc ku jp cut) ((outside_meas ..).diff (Uniform.Cubic.band_meas ..))
    ((pre_meas ..).mul meas) ?_
  intro v vh
  exact far_norm vh loc ku jp sp su tx tp pay (env v)

end HD44.Six.Osc.Retain
