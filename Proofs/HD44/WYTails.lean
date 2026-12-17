import HD44.WRadial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic (len)
open TrialPoly (innerBall ball_meas length_meas)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {p : ℕ} [NeZero p]

namespace Radial

variable (n : ℕ) [NeZero n] (I : Finset (Fin p))

theorem radial_meas :
    Measurable (fun x : I → ℝ => exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)) :=
  (measurable_const.mul (length_meas I)).exp

private theorem split_weight (x : I → ℝ) :
    exp (-√(I.card:ℝ)*√(Dsize n p)*len I x) ≤
    exp (-√(I.card:ℝ)*√(Dsize n p)*len I x/2) * productWeight I x := by
  have a := (abs_sum x).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sqrt_nonneg _) (Real.one_le_sqrt.mpr
      (size_lb (n:=n) (p:=p)))) (show 0 ≤ len I x from sqrt_nonneg _))
  rw [product_exp,←exp_add,exp_le_exp]
  linarith only [a]

private theorem radial_le_product (x : I → ℝ) :
    exp (-√(I.card:ℝ)*√(Dsize n p)*len I x) ≤ productWeight I x := by
  refine (split_weight n I x).trans (mul_le_of_le_one_left ?_ ?_)
  · rw [product_exp]
    exact (exp_pos _).le
  · rw [exp_le_one_iff, neg_mul,neg_mul,neg_div]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)) (by norm_num))

theorem radial_integrable :
    Integrable (fun x : I → ℝ => exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)) := by
  apply Integrable.mono' (product_integral I).1 (radial_meas n I).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact radial_le_product n I x

theorem radial_integral :
    (∫ x : I → ℝ, exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)) ≤
      exp (4*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨hi,eq⟩ := product_integral I
  exact (integral_mono (radial_integrable n I) hi (radial_le_product n I)).trans
    (eq.le.trans (cost n I))

theorem radial_tail (R : ℝ) :
    (∫ x in (innerBall n I R)ᶜ, exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)) ≤
      exp ((4-R/2)*((I.card:ℝ)*Dsize n p)) := by
  let d := exp (-(R/2)*((I.card:ℝ)*Dsize n p))
  have dp : 0 ≤ d := (exp_pos _).le
  have pos (x : I → ℝ) : 0 ≤ productWeight I x := by rw [product_exp]; positivity
  have bound (x : I → ℝ) (hx : x ∈ (innerBall n I R)ᶜ) :
      exp (-√(I.card:ℝ)*√(Dsize n p)*len I x) ≤ d * productWeight I x := by
    have h : R*√(I.card:ℝ)*√(Dsize n p) < len I x := lt_of_not_ge hx
    have a : R*((I.card:ℝ)*Dsize n p) ≤ √(I.card:ℝ)*√(Dsize n p)*len I x := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤
        √(I.card:ℝ)*√(Dsize n p)))
      rw [mul_assoc R,mul_left_comm (√(I.card:ℝ)*√(Dsize n p)) R,←sq,mul_pow,
        sq_sqrt (Nat.cast_nonneg _),sq_sqrt (zero_le_one.trans size_lb)]
    refine (split_weight n I x).trans (mul_le_mul_of_nonneg_right ?_ (pos x))
    unfold d
    rw [exp_le_exp]
    linarith only [a]
  obtain ⟨ig,vol⟩ := product_integral I
  have mg := ig.const_mul d
  refine (setIntegral_mono_on (radial_integrable n I).integrableOn mg.integrableOn
    (ball_meas n I R).compl bound).trans ?_
  refine (setIntegral_le_integral mg (Eventually.of_forall fun x =>
    mul_nonneg dp (pos x))).trans ?_
  rw [integral_const_mul,vol]
  refine (mul_le_mul_of_nonneg_left (cost n I) dp).trans_eq ?_
  unfold d
  rw [←exp_add]
  congr 1
  ring

end Radial

end HD44.Six.Counts.SparseRank.Tiles
