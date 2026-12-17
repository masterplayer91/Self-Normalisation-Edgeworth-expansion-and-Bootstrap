import HD44.Chart
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

def dens0 := (√(2*π))⁻¹
theorem dens0_pos : 0 < dens0 := by unfold dens0; positivity
theorem formula (A : Set ℝ) :
    N.real A = ∫ z in A, gaussianPDFReal 0 1 z := by
  rw [N,Measure.real,gaussianReal_apply_eq_integral _ (by norm_num : (1:NNReal) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg fun y=>gaussianPDFReal_nonneg 0 1 y)]

theorem density (z : ℝ) : gaussianPDFReal 0 1 z = dens0 * exp (-z^2/2) := by
  simp [gaussianPDFReal,dens0]

theorem normal_upper (sp : 0 < s) :
    N.real (Set.Ioi s) ≤ dens0 * (exp (-s^2/2)/s) := by
  have m := neg_neg_of_pos sp
  have i := (integrableOn_exp_mul_Ioi m s).const_mul (dens0 * exp (s^2/2))
  have u (z : ℝ) (_ : z ∈ Set.Ioi s) : gaussianPDFReal 0 1 z ≤
      dens0 * exp (s^2/2) * exp (-s*z) := by
    rw [density,mul_assoc,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg (s-z)])) dens0_pos.le
  rw [formula]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    i measurableSet_Ioi u).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi m,neg_div_neg_eq,←mul_div_assoc,
    mul_assoc,←exp_add,show s^2/2+-s*s = -s^2/2 by ring]
  ring

theorem gauss_price (sp : 0 < s) :
    gaussTail s ≤ 2*dens0 * (exp (-s^2/2)/s) := by
  have e : N.map ((-1:ℝ)*·) = N := by
    rw [N,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext (by norm_num)
  have r : N.real (((-1:ℝ)*·) ⁻¹' Set.Ioi s) = N.real (Set.Ioi s) :=
    (show MeasurePreserving ((-1:ℝ)*·) N N from
      ⟨by fun_prop,e⟩).measureReal_preimage measurableSet_Ioi.nullMeasurableSet
  have sub : {x : ℝ | s < |x|} ⊆ Set.Ioi s ∪ (((-1:ℝ)*·) ⁻¹' Set.Ioi s) := by
    intro z hz
    change s < z ∨ s < -1 * z
    rw [neg_one_mul];exact lt_abs.mp hz
  refine (measureReal_mono (μ:=N) sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [r];linarith only [normal_upper sp]

theorem interval_price {E : Set ℝ} (e : MeasurableSet E)
    (fin : volume E ≠ ⊤) (h : ∀ z ∈ E,gaussianPDFReal 0 1 z ≤ A) :
    N.real E ≤ volume.real E * A := by
  rw [formula]
  exact (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    ((integrableOn_const (μ:=(volume:Measure ℝ)) (s:=E) (C:=A)).mpr
    (Or.inr (lt_top_iff_ne_top.mpr fin))) e h).trans_eq
    (by rw [setIntegral_const,smul_eq_mul])

theorem small_price (sp : 0 < s) :
    N.real (Set.Icc (-s) s) ≤ 2*s*dens0 := by
  have q (z : ℝ) (_ : z ∈ Set.Icc (-s) s) : gaussianPDFReal 0 1 z ≤ dens0 := by
    rw [density];exact mul_le_of_le_one_right dens0_pos.le (exp_le_one_iff.mpr (by nlinarith))
  refine (interval_price measurableSet_Icc (by simp) q).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)];ring

end GaussianPair
end HD44.Six
