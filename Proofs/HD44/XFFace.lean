import HD44.XFRestricted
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

open Annulus
open TrialPoly (covar)
theorem face_bounds {B H L : ℝ} (bn : 1 ≤ B) (hn : 1 ≤ H) (ln : 1 ≤ L) :
    ∃ C : ℝ, 3 ≤ C ∧
    ∀ {p : ℕ} [NeZero p] {P : RowLaw p} {n : ℕ} [NeZero n] {F : Mat p}
      {q a : ℝ} {I : Finset (Fin p)} {v : I → ℝ} {s θ : Vec p},
      ChartBounds P n F q a B → (∀ j, |s j| = 1) → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → v ∈ TrialPoly.innerBall n I H →
      FaceBounds P n F q a θ (extendI I v) s C I.card := by
  have bp := zero_le_one.trans bn
  have hp := zero_le_one.trans hn
  have lp := zero_le_one.trans ln
  have t : 1 ≤ 2*B := by linarith
  refine ⟨2*B*(L+1+H),(show 3 ≤ L+1+H by linarith).trans
    (le_mul_of_one_le_left (by positivity) t),?_⟩
  intro p _ P n _ F q a I v s θ c ss ht tp hv
  let S := (L+1+H)*I.card
  have sn : 0 ≤ S := by unfold S; positivity
  have h := pair_sum ht tp lp hp hv
  have lim : S*(B*eps n p^2) ≤ 2*B*(L+1+H)*I.card*eps n p^2 := by
    rw [mul_assoc (2*B),←mul_assoc S]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg sn bp] :
      S*B ≤ 2*B*S) (sq_nonneg _)
  have lim' : S*(B*eps n p) ≤ 2*B*(L+1+H)*I.card*eps n p := by
    rw [mul_assoc (2*B),←mul_assoc S]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg sn bp] :
      S*B ≤ 2*B*S) eps_pos.le
  constructor
  · rw [mul_assoc (2*B)]
    exact (num_bound ss h).trans (le_mul_of_one_le_left sn t)
  · exact mass_core _ (by positivity) hp lp ht tp hv (fun j =>
      jets_bound (c.raw j 1 (by decide) (by decide)) (c.raw j 2 (by decide) (by decide))
        (c.raw j 3 (by decide) (by decide)))
  · have u := pure_mass c h sn bp (le_refl 1) (by decide)
    rw [sum_one] at u
    simp only [vec_one] at u
    simp only [one_form]
    exact u.trans lim
  · have u := pure_mass c h sn bp (by decide) (le_refl 2)
    rw [sum_two] at u
    simp only [vec_two] at u
    refine le_trans ?_ (u.trans lim)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [two_form,baseTwo,←sub_div]
    exact half_le _
  · have u := third_mass c h sn bp (le_refl 1) (by decide)
    rw [sum_one] at u
    simp only [one_form]
    exact u.trans lim'
  · have u := third_mass c h sn bp (by decide) (le_refl 2)
    rw [sum_two] at u
    refine le_trans ?_ (u.trans lim')
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split_ifs
    · rw [two_form]
      exact half_le _
    exact le_rfl

namespace Annulus
end Annulus
end HD44.Six.Counts.SparseRank.Pop
