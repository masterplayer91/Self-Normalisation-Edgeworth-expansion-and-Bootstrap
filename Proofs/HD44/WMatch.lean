import HD44.WUniform
import HD44.WCore
import HD44.WThresholdEnvelope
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


def BlockCost (F : Mat p) (q : ℝ) (I : Finset (Fin p)) (V A : ℝ) :=
  A^I.card * V * joint (table F q) I

theorem block_add (ne : I.Nonempty) (vn : 0 ≤ V) (an : 0 ≤ A) (bn : 0 ≤ B) (ab : A+B ≤ X) :
    BlockCost F q I V A + BlockCost F q I V B ≤ BlockCost F q I V X := by
  unfold BlockCost
  rw [←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_add_pow_le an bn ne.card_pos.ne').trans
      (pow_le_pow_left₀ (add_nonneg an bn) ab _)) vn) (joint_nn (table_nn _ _) _)

def comparisonCost (η M T κ B : ℝ) :=
  2*(B*(gaussCost * thresholdPrice η M T κ))

theorem cost_nn (η M : ℝ) (kp : 0 < κ) (tu : 1 ≤ T) (bn : 0 ≤ B) :
    0 ≤ comparisonCost η M T κ B :=
  mul_nonneg (by norm_num) (mul_nonneg bn (mul_nonneg gaussCost_pos.le
    (zero_le_one.trans (thresholdPrice_one η M kp tu))))

def SmallBlur (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p))
    (κ σ c₀ R H X : ℝ) : Prop :=
  ∀ u : I → Bool, ∀ x ∈ innerBall n I R,
    ‖innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
        (extendI I x) ν I σ c₀ H -
      innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
        (extendI I x) ν I 0 c₀ H‖ ≤
      X^I.card*goalRate n p*gaussEnvelope Y I κ u x

theorem unsmoothed (tile : OnTile Y W q t ν I κ σ c₀ R H T B)
    (sm : SmallBlur Y q t ν I κ σ c₀ R H X) (ne : I.Nonempty)
    (bn : 0 ≤ B) (xn : 0 ≤ X) (u : I → Bool) (z : I → ℝ) (hz : z ∈ innerBall n I R) :
    ∃ θ : Vec p, On θ I ∧ ∑ j,θ j^2 ≤ spatialScale κ R*((I.card:ℝ)*Dsize n p) ∧
      0 ≤ ∑ j,θ j*extendI I z j ∧
      exp (-frequencyBill R T κ*((I.card:ℝ)*Dsize n p)) +
        ‖lowDensity Y (labels p) (coefficients n (chart Y q t)) (selectSigns I u)
          θ (extendI I z) ν I σ c₀ - (refWave Y q t ν I κ 0 c₀ H u z : ℂ)‖ ≤
      spatialError n I (ballLoss R T κ) (B+X) (colSum Y W I) (gaussEnvelope Y I κ) u z := by
  obtain ⟨θ,ht,up,tx,h⟩ := tile.2 u z hz
  refine ⟨θ,ht,up,tx,?_⟩
  have d : ‖(refWave Y q t ν I κ σ c₀ H u z : ℂ) - (refWave Y q t ν I κ 0 c₀ H u z : ℂ)‖ ≤
      X^I.card*goalRate n p*gaussEnvelope Y I κ u z := by
    rw [refWave,refWave,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (sm u z hz)
  refine (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _
    (refWave Y q t ν I κ σ c₀ H u z : ℂ) _)).trans ?_
  rw [←add_assoc]
  refine (add_le_add h d).trans ?_
  rw [spatialError,spatialError,add_assoc,←add_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have gi : goalRate n p ≤ colSum Y W I :=
    (rate_le Y W).trans (le_add_of_nonneg_right (sum_nonneg fun j _ => cc_nn Y j))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left gi (pow_nonneg xn _))).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (pow_add_pow_le bn xn ne.card_pos.ne') (colSum_nn ..)

theorem mass_ref (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (cp : 0 < c₀)
    (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹) (q t R : ℝ) (z : Vec p) :
    mass I z (fun u => (innerBall n I R).indicator (refWave Y q t ν I κ 0 c₀ H u)) =
      evenCoreMass Y q t ν I κ 0 R H z := by
  rw [mass,←sum_core_mass mn kp law rg cl io hv ne cp rate]
  apply sum_congr rfl
  intro u _
  rw [setIntegral_indicator (ball_meas ..)]
  rfl

end HD44.Six.Counts.SparseRank.Tiles
