import MixSmoothRows
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

def c₀ (ρ : ℝ) := (1-((1+ρ)/2)^2)/8
def c₁ (ρ : ℝ) := exp (-1) * (c₀ ρ/(1+c₀ ρ))
def shape (b ρ : ℝ) := c₁ ρ * min 1 (b^2)⁻¹ /8

theorem c₀_pos (r0 : 0 ≤ ρ) (r1 : ρ < 1) : 0 < c₀ ρ := by
  unfold c₀; nlinarith [mul_pos (sub_pos.mpr r1) (show 0 < 3+ρ by linarith)]

theorem shape_pos (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) : 0 < shape b ρ := by
  have cp := c₀_pos r0 r1
  unfold shape c₁; positivity

theorem remove_offset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ) (a : ℝ) :
    ‖phi μ (fun x => g x - a)‖ = ‖phi μ g‖ := by
  unfold phi
  simp_rw [Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add]
  rw [integral_mul_const,norm_mul,←neg_mul,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem transform_power (μ : Measure (Vec p)) [IsProbabilityMeasure μ] (n m : ℕ)
    (a z : V (p+p)) :
    transform (Measure.pi (fun _ : Fin m => μ)) (fun _ => 1) (block μ n) a z =
    (∫ y,(exp (stepSize n * dot a (centered μ y)):ℂ) *
      Complex.exp ((dot (stepSize n • centered μ y) z:ℂ)*Complex.I) ∂μ)^m := by
  let f := fun y => stepSize n * dot a (centered μ y)
  let g := fun y => dot (stepSize n • centered μ y) z
  let F := fun y => (exp (f y):ℂ)*Complex.exp ((g y:ℂ)*Complex.I)
  let ms : Fin m → MeasureSpace (Vec p) := fun _ => ⟨μ⟩
  have pr := @integral_fintype_prod_eq_prod ℂ _ (Fin m) _ (fun _ => Vec p) (fun _ => F) ms
    (fun _ => inferInstanceAs (SigmaFinite μ))
  change (∫ x,∏ i,F (x i) ∂Measure.pi (fun _ : Fin m => μ)) = ∏ _ : Fin m,∫ y,F y ∂μ at pr
  rw [prod_const,card_univ,Fintype.card_fin] at pr
  change _ = (∫ y,F y ∂μ)^m
  rw [←pr]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have ef : dot a (block μ n x) = ∑ i,f (x i) := by
    simp only [dot,block,mul_sum,f]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  have eg : dot (block μ n x) z = ∑ i,g (x i) := by
    simp only [dot,block,sum_mul,g,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
  change ((1*exp (dot a (block μ n x)):ℝ):ℂ) * Complex.exp ((dot (block μ n x) z:ℂ)*Complex.I) =
    ∏ i,F (x i)
  rw [one_mul,ef,eg,Complex.ofReal_sum,sum_mul,Complex.exp_sum,Real.exp_sum,Complex.ofReal_prod,←prod_mul_distrib]

theorem transform_bound (μ : Measure (Vec p)) [IsProbabilityMeasure μ]
    (bd : ∀ᵐ x ∂μ, ∀ j, |lift x j| ≤ L+L^2+1) (hμ : Component μ b ρ)
    (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) (mn : m ≤ n) (nm : n ≤ 8*m)
    (np : 0 < n) (small : stepSize n * radius p L ≤ 1)
    (a z : V (p+p)) (ha : ∀ i, |a i| ≤ 1) :
    ‖transform (Measure.pi (fun _ : Fin m => μ)) (fun _ => 1) (block μ n) a z‖ ≤
    exp ((radius p L)^2) * exp (-shape b ρ * min (∑ i,z i^2) n) := by
  let h := stepSize n
  let f := fun y => h * dot a (centered μ y)
  let g := fun y => dot (h • centered μ y) z
  have hp : 0 < h := by unfold h stepSize;positivity
  have cm := centered_m μ
  have mf : Measurable f := by unfold f dot; fun_prop
  have mg : Measurable g := by unfold g dot; fun_prop
  obtain ⟨ax,az⟩ := lift_bounds μ bd a ha
  have dx : ∀ᵐ y ∂μ, |f y| ≤ stepSize n * radius p L := by
    filter_upwards [ax] with y hy
    rw [show f y = h * dot a (centered μ y) from rfl,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hy hp.le
  have ef : (∫ y,f y ∂μ)=0 := by unfold f;rw [integral_const_mul,az,mul_zero]
  let e := ∑ i,z i^2
  have en : 0 ≤ e := sum_nonneg fun _ _ => sq_nonneg _
  let u := min 1 (h^2*e/b^2)
  have un : 0 ≤ u := by unfold u;positivity
  have damp : ‖phi μ g‖ ≤ exp (-(c₀ ρ * u)) := by
    have eg : g = fun y => dot (h • lift y) z - dot (h • center μ) z := by
      funext y
      simp only [g,dot,centered,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
    rw [eg,remove_offset]
    exact lift_char μ hμ z hp
  have d := tilt_row μ f g mf mg dx small ef (c₀_pos r0 r1) un (min_le_left ..) damp
  rw [transform_power,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) d m).trans
  rw [← Real.exp_nat_mul,←exp_add]
  apply exp_le_exp.mpr
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have mn' : (m:ℝ) ≤ n := by exact_mod_cast mn
  have nm' : (n:ℝ) ≤ 8*m := by exact_mod_cast nm
  have sc : (n:ℝ)*h^2=1 := by unfold h stepSize;rw [inv_pow,sq_sqrt nr.le,mul_inv_cancel₀ nr.ne']
  have c1 : 0 < c₁ ρ := by have := c₀_pos r0 r1;unfold c₁;positivity
  have dampScale : shape b ρ* min e n ≤ m*(c₁ ρ*u) := by
    have q : min 1 (b^2)⁻¹ * min e n ≤ n*u := damping_scale en nr bp sc
    have q' := q.trans (mul_le_mul_of_nonneg_right nm' un)
    unfold shape
    nlinarith only [mul_le_mul_of_nonneg_left q' c1.le]
  have cost : (m:ℝ)*(h*radius p L)^2 ≤ (radius p L)^2 := by
    rw [mul_pow,←mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul_of_nonneg_right mn' (sq_nonneg _)).trans_eq sc)
  change (m:ℝ)*((h*radius p L)^2-c₁ ρ*u) ≤ (radius p L)^2+-shape b ρ * min e n
  linarith only [cost,dampScale]

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.transform_bound
