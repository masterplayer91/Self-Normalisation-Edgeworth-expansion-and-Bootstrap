import HD44.WRadialProduct
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open Uniform.Cubic (len len_sq orthant orthant_meas)
open TrialPoly (innerBall ball_meas)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)}
variable {f : (I → ℝ) → ℝ} {C G H : ℝ}

namespace Radial

lemma major (ine : I.Nonempty) (hp : 1 ≤ H) (gp : 2*(C+G+4) ≤ H)
    (bd : ∀ x : I → ℝ, 0 < len I x →
      |f x| ≤ exp (C*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x))
    (x : I → ℝ) (hx : x ∉ innerBall n I H) :
    |f x| ≤ exp (-(G+4)*((I.card:ℝ)*Dsize n p)) * productWeight I x := by
  have ku : 0 < (I.card:ℝ) := by exact_mod_cast ine.card_pos
  have hu := zero_lt_one.trans_le hp
  have ds := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le ds
  have h : H*√(I.card:ℝ)*√(Dsize n p) < len I x := lt_of_not_ge hx
  have xp : 0 < len I x := (by positivity : 0 < H*√(I.card:ℝ)*√(Dsize n p)).trans h
  have a : H*((I.card:ℝ)*Dsize n p) ≤ √(I.card:ℝ)*√(Dsize n p)*len I x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤
      √(I.card:ℝ)*√(Dsize n p)))
    rw [mul_assoc H,mul_left_comm (√(I.card:ℝ)*√(Dsize n p)) H,←sq,mul_pow,sq_sqrt ku.le,sq_sqrt dp.le]
  have b := (abs_sum x).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sqrt_nonneg _) (Real.one_le_sqrt.mpr ds)) xp.le)
  refine (bd x xp).trans ?_
  rw [product_exp,←exp_add,exp_le_exp]
  linarith only [a,b,mul_le_mul_of_nonneg_right gp
    (show 0 ≤ (I.card:ℝ)*Dsize n p by positivity)]

lemma cost (n : ℕ) [NeZero n] (I : Finset (Fin p)) :
    (4:ℝ)^I.card ≤ exp (4*((I.card:ℝ)*Dsize n p)) := by
  rw [mul_left_comm,exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  linarith only [size_lb (n:=n) (p:=p),Real.add_one_le_exp (4*Dsize n p)]

lemma restrict (ine : I.Nonempty) (hp : 1 ≤ H) (gp : 2*(C+G+4) ≤ H)
    (mf : Measurable f) (bd : ∀ x : I → ℝ, 0 < len I x →
      |f x| ≤ exp (C*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x))
    {E : Set (I → ℝ)} (me : MeasurableSet E) (sub : E ⊆ (innerBall n I H)ᶜ) :
    IntegrableOn f E ∧
      (∫ x in E, |f x|) ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  let d := exp (-(G+4)*((I.card:ℝ)*Dsize n p))
  have dp : 0 ≤ d := (exp_pos _).le
  obtain ⟨ig,vol⟩ := product_integral I
  have mg := ig.const_mul d
  have bound : ∀ x ∈ E, |f x| ≤ d * productWeight I x :=
    fun x hx => major ine hp gp bd x (sub hx)
  have hi : IntegrableOn f E := Integrable.mono' mg.integrableOn mf.aestronglyMeasurable
    ((ae_restrict_iff' me).mpr (Eventually.of_forall bound))
  refine ⟨hi,?_⟩
  have ia : IntegrableOn (fun x => |f x|) E := hi.abs
  refine (setIntegral_mono_on ia mg.integrableOn me bound).trans ?_
  refine (setIntegral_le_integral mg (Eventually.of_forall fun x =>
    mul_nonneg dp (show 0 ≤ productWeight I x by rw [product_exp]; positivity))).trans ?_
  rw [integral_const_mul,vol]
  refine (mul_le_mul_of_nonneg_left (cost n I) dp).trans_eq ?_
  unfold d
  rw [←exp_add]
  congr 1
  ring

end Radial

theorem radial_integrable (ine : I.Nonempty) (hp : 1 ≤ H) (gp : 2*(C+G+4) ≤ H)
    (mf : Measurable f) (bd : ∀ x : I → ℝ, 0 < len I x →
      |f x| ≤ exp (C*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x)) :
    IntegrableOn f (innerBall n I H)ᶜ :=
  (Radial.restrict ine hp gp mf bd (ball_meas n I H).compl (Set.Subset.refl _)).1

theorem radial_tail (ine : I.Nonempty) (hp : 1 ≤ H) (gp : 2*(C+G+4) ≤ H)
    (mf : Measurable f) (bd : ∀ x : I → ℝ, 0 < len I x →
      |f x| ≤ exp (C*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x)) :
    (∫ x in (innerBall n I H)ᶜ, |f x|) ≤ exp (-G*((I.card:ℝ)*Dsize n p)) :=
  (Radial.restrict ine hp gp mf bd (ball_meas n I H).compl (Set.Subset.refl _)).2

theorem radial_orthant (ine : I.Nonempty) (hp : 1 ≤ H) (gp : 2*(C+G+4) ≤ H)
    (mf : Measurable f) (bd : ∀ x : I → ℝ, 0 < len I x →
      |f x| ≤ exp (C*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x)) (t : Vec p) :
    (∫ x in Uniform.Cubic.orthant I t \ innerBall n I H, |f x|) ≤ exp (-G*((I.card:ℝ)*Dsize n p)) :=
  (Radial.restrict ine hp gp mf bd ((Uniform.Cubic.orthant_meas I t).diff (ball_meas n I H))
    (fun _ hx => hx.2)).2

end HD44.Six.Counts.SparseRank.Tiles
