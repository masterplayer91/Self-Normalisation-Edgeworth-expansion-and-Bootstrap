import MixSmoothFreq
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

def pair (k : ℕ) : V k →L[ℝ] V k →L[ℝ] ℝ :=
  (2*π)⁻¹ • ∑ i : Fin k, (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k => ℝ) i).smulRight
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k => ℝ) i)

theorem pair_apply (z y : V k) :
    pair k z y = (2*π)⁻¹ * dot y z := by
  simp [pair,dot,ContinuousLinearMap.sum_apply,mul_comm]

def wave (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_add (t s : ℝ) : wave (t+s) = wave t * wave s := by
  unfold wave
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

def spec (σ : ℝ) (d : V k → ℂ) (z : V k) := (massCoef k σ:ℂ)*d z

def synth (σ : ℝ) (d : V k → ℂ) :=
  VectorFourier.fourierIntegral Real.fourierChar (freq k)
    (σ⁻¹ • pair k).toLinearMap₂ (spec σ d)

theorem synth_eq (σ : ℝ) (d : V k → ℂ) (y : V k) :
    synth σ d y = (massCoef k σ:ℂ) *
      ∫ z,wave (-(σ⁻¹*dot y z))*d z ∂freq k := by
  rw [←integral_const_mul]
  unfold synth VectorFourier.fourierIntegral
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ((fourierChar (-(σ⁻¹ • pair k) z y)):ℂ) * spec σ d z = _
  rw [Real.fourierChar_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,pair_apply,show 2*π* -(σ⁻¹*((2*π)⁻¹*dot y z)) = -(σ⁻¹*dot y z) by
      linear_combination -(σ⁻¹*dot y z)*mul_inv_cancel₀ (by positivity : 2*π ≠ 0)]
  unfold spec wave; ring

theorem synth_deriv {D : ℕ} (sp : 0 < σ) (d : V k → ℂ) (md : Measurable d)
    (im : ∀ j : ℕ, j ≤ D → Integrable (fun z => ‖z‖^j*‖d z‖) (freq k)) :
    ContDiff ℝ (D:ℕ) (synth σ d) ∧
    ∀ j ≤ D, ∀ y, ‖iteratedFDeriv ℝ j (synth σ d) y‖ ≤
      (2*π*‖pair k‖)^j * (massCoef k σ * σ⁻¹^j * (∫ z, ‖z‖^j*‖d z‖ ∂freq k)) := by
  let P := massCoef k σ
  have pp : 0 < P := by unfold P massCoef;positivity
  let L := σ⁻¹ • pair k
  have hm : AEStronglyMeasurable (spec σ d) (freq k) :=
    (measurable_const.mul md).aestronglyMeasurable
  have ev (j : ℕ) (z : V k) :
      ‖z‖^j*‖spec σ d z‖ = P * (‖z‖^j*‖d z‖) := by
    rw [spec,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp]
    unfold P; ring
  have hi (j : ℕ) (hj : (j:ℕ∞) ≤ (D:ℕ)) :
      Integrable (fun z => ‖z‖^j * ‖spec σ d z‖) (freq k) := by
    simp_rw [ev]
    exact (im j (by exact_mod_cast hj)).const_mul _
  refine ⟨VectorFourier.contDiff_fourierIntegral L hi,?_⟩
  intro j hj y
  have de := VectorFourier.iteratedFDeriv_fourierIntegral (N:=(D:ℕ)) L hi hm
    (by exact_mod_cast hj : (j:ℕ∞) ≤ (D:ℕ))
  change ‖iteratedFDeriv ℝ j (VectorFourier.fourierIntegral Real.fourierChar (freq k)
    L.toLinearMap₂ (spec σ d)) y‖ ≤ _
  rw [de]
  apply (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans
  let R := (2*π*‖L‖)^j
  have b (z : V k) : ‖VectorFourier.fourierPowSMulRight L (spec σ d) z j‖ ≤
      R * (‖z‖^j * ‖spec σ d z‖) := by
    rw [←mul_assoc]
    exact VectorFourier.norm_fourierPowSMulRight_le L _ _ _
  have ip := (hi j (by exact_mod_cast hj)).const_mul R
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ip (ae_of_all _ b)).trans
  simp_rw [ev]
  rw [integral_const_mul,integral_const_mul]
  have q : R ≤ (2*π*‖pair k‖)^j * σ⁻¹^j := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have b := ContinuousLinearMap.opNorm_smul_le σ⁻¹ (pair k)
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp)] at b
    apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*π)).trans_eq
    ring
  apply (mul_le_mul_of_nonneg_right q (mul_nonneg pp.le
    (integral_nonneg (μ:=freq k) (fun z => by positivity) : 0 ≤ ∫ z, ‖z‖^j*‖d z‖ ∂freq k))).trans_eq
  unfold P; ring

end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.synth_deriv
