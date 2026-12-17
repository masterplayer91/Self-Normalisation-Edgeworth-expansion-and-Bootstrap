import HD44.XTailMoves
import HD44.XFFinal
import HD44.XCCut
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}

open Tiles (symbolMass fullMass)
variable {Z₀ : ℝ}


def finalPrice (Z L W B C T κ : ℝ) :=
  corePrice Z L W T κ + movePrice Z B T κ + jetPrice Z C T κ

theorem four_gaps {t u v w m d e : ℝ}
    (hk : 0 < k) (dn : 0 ≤ d)
    (an : 0 ≤ A) (bn : 0 ≤ B) (cn : 0 ≤ C)
    (lo : 1 ≤ N) (top : A+B+C ≤ N)
    (a : |t-u| ≤ e/8 + A^k*d)
    (b : |u-v| ≤ B^k*d)
    (c : |v-w| ≤ C^k*d)
    (f : |w-m| ≤ e/8) :
    |t-m| ≤ N^(2*k) * d + e/4 := by
  have ab := power_sum_le an bn hk
  have ac := power_sum_le (add_nonneg an bn) cn hk
  have p : A^k+B^k+C^k ≤ N^(2*k) := by
    rw [pow_mul]
    exact ((add_le_add ab le_rfl).trans ac).trans (pow_le_pow_left₀
      (add_nonneg (add_nonneg an bn) cn) (top.trans (le_self_pow₀ lo (by decide))) _)
  have h := mul_le_mul_of_nonneg_right p dn
  linarith only [h,a,b,c,f,abs_sub_le t u m,abs_sub_le u v m,abs_sub_le v w m]

theorem inner_mono (n : ℕ) (I : Finset (Fin p)) (hw : H ≤ W) :
    innerBall n I H ⊆ innerBall n I W := by
  intro v hv
  exact le_trans hv (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (sqrt_nonneg _)) (sqrt_nonneg _))

theorem waves_mono (wd : WaveBounds P n q a f R I L c U H E) (hw : H ≤ W) :
    WaveBounds P n q a f R I L c U W E := by
  intro s θ v hs ht tp hv
  obtain ⟨e,h⟩ := wd s θ v hs ht tp hv
  exact ⟨e,fun i => h (fun h => i (inner_mono n I hw h))⟩

open scoped Osc.Cubic.Observed
theorem chart_jets (ch : ChartBounds P n F q a B) :
    ∀ j, ∑ g, |Osc.Cubic.Observed.jets n (Osc.Cubic.Observed.movingFace P n q a j) g| ≤ 2*B :=
  fun j => Osc.Cubic.Observed.jets_bound (ch.raw j 1 le_rfl (by decide))
    (ch.raw j 2 (by decide) (by decide)) (ch.raw j 3 (by decide) le_rfl)

theorem eps_shift_small (rs : goalRate n p < (C^2)⁻¹) : C * eps n p^2 ≤ 1 := by
  by_cases z : C = 0
  · simp [z]
  rw [← one_div] at rs
  have h := (lt_div_iff₀ (sq_pos_of_ne_zero z)).mp rs
  have u : (C * eps n p ^ 2)^2 ≤ 1 := by
    rw [mul_pow,←pow_mul,show (2:ℕ)*2=4 by decide,rate_eq,mul_comm]
    exact h.le
  nlinarith only [u]

end HD44.Six.Counts.SparseRank.Pop
