import HD44.ChartOrthants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

open GaussianPair (dens0 density N)
open Counts.SparseRank (kernelBlock tailKernel tailKernel_eq)

def faceThreshold (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (t : Vec p) (j : Fin p) (w : Vec n) := t j + shift Y l a j w

/-- Exact comparison with the absolute-score Gaussian kernel used by
TrialKernel. Nonnegative thresholds make the two signs disjoint. -/
theorem fitted_orthants (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (t : Vec p) (I : Finset (Fin p)) (sp : 0 < σ) (ν : ProbabilityMeasure ℝ) (h : ℝ)
    (pos : ∀ w ∈ chart Y l 51,∀ j ∈ I,0 ≤ faceThreshold Y l a t j w + h) :
    kernelBlock (sample ν n) (fitLinear Y) (faceThreshold Y l a t) I (chart Y l 51) σ h =
    ∑ u : I → Bool, ∫ x in orthant I (fun j => t j+h),
      smoothDensity Y l a (selectSigns I u) (extendI I x) ν I σ := by
  let b := fun j => t j+h
  have pr (w) (hw : w ∈ chart Y l 51) (j) (hj : j ∈ I) :
      0 ≤ b j+shift Y l a j w := by
    have e := pos w hw j hj
    unfold faceThreshold at e
    unfold b
    linarith
  have eq (w : Vec n) (j) :
      faceThreshold Y l a t j w+h = b j+shift Y l a j w := by
    unfold faceThreshold b
    ring
  have hi (u : I → Bool) : Integrable
      (fun w => ∫ x,cutProd Y l a (selectSigns I u) b I σ w x)
      ((sample ν n).restrict (chart Y l 51)) :=
    (cut_joint Y l a (selectSigns I u) b I sp ν).integral_prod_left
  unfold kernelBlock
  simp_rw [eq,←signed_orthant Y l a _ _ I sp ν]
  rw [←integral_finset_sum _ (fun u _ => hi u)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (chart_meas Y l 51)] with w hw
  exact split_product Y l a b I sp w (pr w hw)

theorem chart_shift (ca : ∀ j, ∑ i, |a j i| ≤ C) (hw : w ∈ chart Y l 51) (j : Fin p) :
    |shift Y l a j w| ≤ C*51^3/√(Dsize n p) := by
  rw [shift,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right
    ((bounded_poly (by norm_num) (show within 51 (realized Y l w) from hw) (a j)).trans
      (mul_le_mul_of_nonneg_right (ca j) (by norm_num))) (Real.sqrt_nonneg _)

theorem uniform_sign_split (C : ℝ) (bp : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (Y : Rows n p) (ι : Type) [Fintype ι] (l : Labels ι p) (a : Fin p → ι → ℝ),
      (∀ j, ∑ i, |a j i| ≤ C) →
    ∀ (t : Vec p) (I : Finset (Fin p)) (σ : ℝ), 0 < σ → ∀ (ν : ProbabilityMeasure ℝ) (h : ℝ),
      (∀ j ∈ I, b ≤ t j + h) →
    kernelBlock (sample ν n) (fitLinear Y) (faceThreshold Y l a t) I (chart Y l 51) σ h =
    ∑ u : I → Bool, ∫ x in orthant I (fun j => t j+h),
      smoothDensity Y l a (selectSigns I u) (extendI I x) ν I σ := by
  let D := (C*51^3/b)^2
  refine ⟨exp (-D)^4,by positivity,?_⟩
  intro n p hn hp rate Y ι inst l a ca t I σ sp ν h base
  have z := cutoff_log rate
  have dd : D ≤ Dsize n p := by
    have dn : 0 ≤ D := sq_nonneg _
    linarith [ (log_dim_room (n:=n) (p:=p)).2 ]
  have f : C*51^3/√(Dsize n p) ≤ b := by
    have dp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
    rw [div_le_iff₀ dp,mul_comm b,←div_le_iff₀ bp]
    exact Real.le_sqrt_of_sq_le dd
  refine fitted_orthants Y l a t I sp ν h ?_
  intro w hw j hj
  unfold faceThreshold
  linarith only [neg_le_abs (shift Y l a j w),chart_shift ca hw j,f,base j hj]

end Cubic
end Uniform
end HD44.Six
