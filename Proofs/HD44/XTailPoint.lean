import HD44.VObserved
import HD44.WTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open Osc.Retain
open TrialPoly (innerBall)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}


theorem observed_density_meas (P : RowLaw p) (ym : ∀ j, Measurable (Y j))
    (z : Vec p) (D : Set (Rows n p)) (I : Finset (Fin p)) (σ : ℝ) (u : I → Bool) :
    Measurable (signedDensity P Y z D I σ u) := by
  have m (j : Fin p) := point_meas ym z (selectSigns I u) j
  have h : Measurable (fun d : (I → ℝ) × Rows n p =>
      ∏ j : I,Uniform.Cubic.normalDensity σ (point Y z (selectSigns I u) d.2 j - extendI I d.1 j)) := by
    have e (j : Fin p) := Uniform.Cubic.extend_meas I j
    unfold Uniform.Cubic.normalDensity
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν:=(sample P n).restrict D)).measurable

def observedCost (M K : ℝ) := 1 + (tiltPrice M K 1 + 1) + (2*√Real.pi+2)

theorem observed_spatial_point (law : Laws P M κ K b ρ)
    (norm : ∀ j,(f j).Normalized n P A)
    (hf : ∀ j,Y j = (f j).face) (ha : ∀ j,(f j).const = z j)
    (rn : 0 ≤ R) (room : (1+1)*A*R^3 ≤ Dsize n p) (cut : goalRate n p < tiltLimit 1)
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (sp : 0 < σ) (su : σ ≤ 1) (low : 1 ≤ σ*(n:ℝ)^2)
    (u : I → Bool) (x : I → ℝ) (lp : 0 < len I x) :
    |signedDensity P Y z (Osc.Retain.region n f R) I σ u x| ≤
      exp (observedCost M K*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x) := by
  obtain ⟨θ,ht,tp,tx⟩ := spatial_tilt n lp
  let s := selectSigns I u
  let d := (I.card:ℝ)*Dsize n p
  let r := √(I.card:ℝ)*√(Dsize n p)*len I x
  let C := exp ((1+(tiltPrice M K 1+1))*d-r)
  have cn : 0 ≤ C := (exp_pos _).le
  have ds : On (fun j => s j*θ j) I := fun j hj => by simp [ht j hj]
  have ts : ∑ j,(s j*θ j)^2 ≤ 1*((I.card:ℝ)*Dsize n p) := by
    refine le_trans (le_of_eq (sum_congr rfl (fun j _ => ?_))) tp.le
    rw [mul_pow,←sq_abs (s j),show |s j| = 1 from select_abs I u j,one_pow,one_mul]
  have ub := tilt_upper law ds ine io ts zero_le_one cut
  let E := Osc.Retain.region n f R
  have pt (v : I → ℝ) :
      ‖Osc.Retain.inversion P Y z E s θ (extendI I x) I σ v‖ ≤ C * gau σ I v := by
    rw [Osc.Retain.inversion,norm_mul]
    have t := region_transform norm hf ha rn zero_le_one ht tp.le ub room v
    refine (mul_le_mul (spatial_prefactor sp su tp.le tx v) t (norm_nonneg _)
      (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans_eq ?_
    unfold C d r
    rw [mul_right_comm,←exp_add]
    congr 2
    ring
  obtain ⟨ig,base⟩ := Uniform.Cubic.gau_volume I sp low
  have est := norm_integral_le_of_norm_le (ig.const_mul C) (Eventually.of_forall pt)
  have me : MeasurableSet E := fullBase_meas ..
  rw [(Osc.Retain.density_identity P (region_meas_faces hf) me
    (region_point norm hf ha rn s) ht (extendI I x) sp).2,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ (2*Real.pi)^I.card by positivity),
    integral_const_mul] at est
  have hi : 1 ≤ (2*Real.pi)^I.card := one_le_pow₀ (by linarith [Real.two_le_pi])
  refine ((le_mul_of_one_le_left (abs_nonneg _) hi).trans
    (est.trans (mul_le_mul_of_nonneg_left base cn))).trans_eq ?_
  unfold C d r observedCost
  rw [←exp_add]
  congr 1
  ring

end HD44.Six.Counts.SparseRank.Tiles
