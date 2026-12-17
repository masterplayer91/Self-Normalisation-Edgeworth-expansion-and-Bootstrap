import MixSmoothDamping
import MixSmoothInverse
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

variable {Ω : Type*} [MeasurableSpace Ω]

def band (μ : Measure Ω) (X : Ω → V k) (σ : ℝ) (a z : V k) : ℂ :=
  wave (dot (σ • a) z)*transform μ (fun _ => 1) X a (σ⁻¹ • z)

theorem band_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V k)
    (hm : Measurable X) (σ : ℝ) (a : V k) : Measurable (band μ X σ a) := by
  let H := fun (z : V k) x =>
    ((1 * exp (dot a (X x)):ℝ):ℂ) * wave (dot (X x) (σ⁻¹ • z))
  have mh : Measurable (Function.uncurry H) := by
    unfold H Function.uncurry wave dot;fun_prop
  exact (show Measurable (fun z => wave (dot (σ • a) z)) by unfold wave dot;fun_prop).mul
    mh.stronglyMeasurable.integral_prod_right.measurable

theorem band_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → V k) (hm : Measurable X)
    (sp : 0 < σ) (a : V k)
    (hi : Integrable (fun x => 1*exp (dot a (X x))) μ) (y : V k) :
    (density σ μ (fun _ => 1) X y:ℂ) =
    (exp (-dot a y+σ^2*dot a a/2):ℂ) * synth σ (band μ X σ a) y := by
  have sd (u : V k) : dot (σ • a) (σ⁻¹ • u) = dot a u := by
    unfold dot;apply sum_congr rfl;intro i _
    simp only [Pi.smul_apply,smul_eq_mul];field_simp;ring
  have sa : dot (σ • a) (σ • a) = σ^2 * dot a a := by
    unfold dot;rw [mul_sum];apply sum_congr rfl;intro i _
    simp only [Pi.smul_apply,smul_eq_mul];ring
  have sdy (z : V k) : dot (σ • a - σ⁻¹ • y) z = -(σ⁻¹*dot y z)+dot (σ • a) z := by
    unfold dot
    rw [mul_sum,←sum_neg_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  have flip (u z : V k) : dot (σ⁻¹ • u) z = dot u (σ⁻¹ • z) := by
    unfold dot;apply sum_congr rfl;intro i _
    simp only [Pi.smul_apply,smul_eq_mul];ring
  have eq (z : V k) : transform μ (fun _ => 1) (fun x => σ⁻¹ • X x) (σ • a) z =
      transform μ (fun _ => 1) X a (σ⁻¹ • z) := by
    unfold transform; simp only [sd,flip]
  have id := shifted_gaussian_inversion μ (fun _ => 1) (fun x => σ⁻¹ • X x)
    (σ • a) (σ⁻¹ • y) measurable_const (measurable_const.smul hm) (by simpa only [sd] using hi)
  rw [sd,sa] at id
  rw [density,Complex.ofReal_mul,id,synth_eq]
  change (massCoef k σ:ℂ) * ((exp (-dot a y+σ^2*dot a a/2):ℂ) *
    ∫ z,wave (dot (σ • a - σ⁻¹ • y) z) * transform μ (fun _=>1)
      (fun x=>σ⁻¹ • X x) (σ • a) z ∂freq k) = _
  simp only [eq,sdy,wave_add,band,mul_assoc]
  ring

theorem block_int (μ : Measure (Vec p)) [IsProbabilityMeasure μ]
    (bd : ∀ᵐ x ∂μ, ∀ j, |lift x j| ≤ L+L^2+1)
    (n m : ℕ) (a : V (p+p)) (ha : ∀ i, |a i| ≤ 1) :
    Integrable (fun x => 1*exp (dot a (block μ n x))) (Measure.pi (fun _ : Fin m => μ)) := by
  have c := block_m μ n m
  have hi : ∀ᵐ x ∂(Measure.pi (fun _ : Fin m => μ)), ∀ i, |dot a (centered μ (x i))| ≤ radius p L := by
    apply ae_all_iff.mpr
    intro i
    exact (row_eval (p:=p) ⟨μ,inferInstance⟩ i).quasiMeasurePreserving.ae (lift_bounds μ bd a ha).1
  apply (integrable_const (exp ((m:ℝ)*(stepSize n * radius p L)))).mono'
    (by apply Measurable.aestronglyMeasurable; unfold dot;fun_prop)
  filter_upwards [hi] with x hx
  rw [one_mul,Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  have ef : dot a (block μ n x) = ∑ i,stepSize n * dot a (centered μ (x i)) := by
    simp only [dot,block,mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  rw [ef]
  exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hx i))
    (by unfold stepSize;positivity : 0 ≤ stepSize n))).trans_eq (by simp)

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.band_eq
