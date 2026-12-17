import MixSmoothTilt
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 400000

def lift (x : Vec p) : V (p+p) := Fin.append x (fun i => x i ^ 2 - 1)
def center (μ : Measure (Vec p)) : V (p+p) := fun j => ∫ x,lift x j ∂μ
def centered (μ : Measure (Vec p)) (x : Vec p) : V (p+p) := lift x - center μ
def block (μ : Measure (Vec p)) (n : ℕ) (x : Rows m p) : V (p+p) :=
  fun j => ∑ i, stepSize n * centered μ (x i) j
def radius (p : ℕ) (L : ℝ) := ((p+p:ℕ):ℝ) * (2*(L+L^2+1))

theorem lift_m : Measurable (lift (p:=p)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.addCases (m:=p) (n:=p) ?_ ?_ i
  · intro j; simp only [lift,Fin.append_left]; fun_prop
  · intro j; simp only [lift,Fin.append_right]; fun_prop

theorem lift_ae (P : RowLaw p) (hL : 0 < L) (h : (P:Measure (Vec p)).real (discard L) < 1) :
    ∀ᵐ x ∂boundedLaw P L, ∀ j, |lift x j| ≤ L+L^2+1 := by
  have m := (keepWeight_facts P L h).1
  apply (ae_withDensity_iff m.ennreal_ofReal).mpr
  refine ae_of_all _ fun x hx => ?_
  have ne : keepWeight P L x ≠ 0 := by intro he; simp [he] at hx
  have bd := (cut_on_component P (le_refl L) x ne).1
  intro i
  refine Fin.addCases (m:=p) (n:=p) ?_ ?_ i
  · intro j; simp only [lift,Fin.append_left]; nlinarith [bd j]
  · intro j; simp only [lift,Fin.append_right]; apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x j),pow_le_pow_left₀ (abs_nonneg _) (bd j) 2,sq_abs (x j)]

theorem centered_m (μ : Measure (Vec p)) : Measurable (centered μ) :=
  lift_m.sub_const _

theorem block_m (μ : Measure (Vec p)) (n m : ℕ) : Measurable (block (m:=m) μ n) := by
  have cm := centered_m μ
  unfold block
  fun_prop

theorem lift_bounds (μ : Measure (Vec p)) [IsProbabilityMeasure μ]
    (bd : ∀ᵐ x ∂μ, ∀ j, |lift x j| ≤ L+L^2+1) (a : V (p+p)) (ha : ∀ i, |a i| ≤ 1) :
    (∀ᵐ x ∂μ, |dot a (centered μ x)| ≤ radius p L) ∧
    (∫ x,dot a (centered μ x) ∂μ) = 0 := by
  have hi (j : Fin (p+p)) : Integrable (fun x => lift x j) μ := by
    apply (integrable_const (L+L^2+1)).mono' ((measurable_pi_apply _).comp lift_m).aestronglyMeasurable
    filter_upwards [bd] with x hx
    rw [Real.norm_eq_abs];exact hx j
  have cb (j : Fin (p+p)) : |center μ j| ≤ L+L^2+1 := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (integrable_const (L+L^2+1)) _).trans_eq
    · simp
    filter_upwards [bd] with x hx
    rw [Real.norm_eq_abs];exact hx j
  constructor
  · filter_upwards [bd] with x hx
    apply (abs_sum_le_sum_abs _ _).trans
    have h (i : Fin (p+p)) (_ : i ∈ univ) : |a i * centered μ x i| ≤ 2*(L+L^2+1) := by
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans
      exact (abs_sub ..).trans ((add_le_add (hx i) (cb i)).trans_eq (two_mul _).symm)
    exact (sum_le_sum h).trans_eq (by simp [radius])
  · unfold dot
    have h (i : Fin (p+p)) (_ : i ∈ univ) : Integrable (fun x => a i * centered μ x i) μ :=
      ((hi i).sub (integrable_const _)).const_mul _
    rw [integral_finset_sum _ h]
    apply sum_eq_zero; intro i _
    rw [integral_const_mul]
    simp only [centered,Pi.sub_apply]
    rw [integral_sub (hi i) (integrable_const _)]
    simp [center]

def Component (μ : Measure (Vec p)) (b ρ : ℝ) : Prop :=
  ∀ (u v : Vec p) (r : ℝ), 0 < r → r^2 ≤ ∑ j, ((u j)^2+(v j)^2) →
    ‖phi (Measure.pi fun _ : Fin 1 => μ)
      (fun x => ∑ i, ∑ j, (u j*x i j+v j*((x i j)^2-1)))‖ ≤
      exp (-(1:ℝ)*((1-((1+ρ)/2)^2)/8)*min 1 (r^2/b^2))

theorem lift_char (μ : Measure (Vec p)) [IsProbabilityMeasure μ] (hμ : Component μ b ρ)
    (z : V (p+p)) {h : ℝ} (hp0 : 0 < h) :
    ‖phi μ (fun x => dot (h • lift x) z)‖ ≤
      exp (-(((1-((1+ρ)/2)^2)/8)*min 1 (h^2*(∑ i,z i^2)/b^2))) := by
  let u := fun j : Fin p => h*z (Fin.castAdd p j)
  let v := fun j : Fin p => h*z (Fin.natAdd p j)
  let f := fun x : Vec p => ∑ j, (u j*x j+v j*((x j)^2-1))
  let e := ∑ i,z i^2
  have en : 0 ≤ e := sum_nonneg fun _ _ => sq_nonneg _
  have fe : (fun x : Vec p => dot (h • lift x) z) = f := by
    funext x
    rw [dot,Fin.sum_univ_add,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [lift,Pi.smul_apply,smul_eq_mul,Fin.append_left,Fin.append_right,u,v];ring
  rw [fe]
  by_cases ez : e = 0
  · rw [show (∑ i,z i^2)=0 from ez,mul_zero,zero_div,min_eq_right zero_le_one,mul_zero,neg_zero,exp_zero]
    exact (norm_integral_le_of_norm_le (integrable_const (μ:=μ) (1:ℝ))
      (ae_of_all _ (fun x => (Complex.norm_exp_ofReal_mul_I (f x)).le))).trans_eq (by simp)
  have freq : (h*√e)^2 ≤ ∑ j, (u j^2+v j^2) := by
    rw [mul_pow,sq_sqrt en,show e=(∑ i,z i^2) from rfl,Fin.sum_univ_add,← sum_add_distrib,mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    unfold u v;ring
  have H := hμ u v (h*√e) (mul_pos hp0 (sqrt_pos.mpr (lt_of_le_of_ne en (Ne.symm ez)))) freq
  change ‖phi (Measure.pi (fun _ : Fin 1 => μ)) (fun x => ∑ i,f (x i))‖ ≤ _ at H
  rw [independent_phases (fun _ : Fin 1 => μ) (fun _ => f)] at H
  simpa only [prod_const,card_univ,Fintype.card_fin,pow_one,Nat.cast_one,neg_mul,one_mul,
    mul_pow,sq_sqrt en,e] using H

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.lift_char
