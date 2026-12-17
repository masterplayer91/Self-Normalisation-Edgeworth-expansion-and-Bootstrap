import SelfNormalized.Section825RunEndpoint
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [NeZero p]

theorem third_price {x:Fin n→Fin p→ℝ} {z:RankPlane p}
    {M:ℝ} (bd:∀α∈Icc (0:ℝ) 1, (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 4,
      ‖mixedFourth ν α x D z‖)≤ M):
    ‖thirdError ν x z‖ ≤ 4*M:=by
  rw [third_error_id]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4*M) ?_).trans_eq (by norm_num)
  intro α ha
  rw [uIoc_of_le zero_le_one] at ha
  have t:‖1-(α:ℂ)‖ ≤1:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2])
  rw [norm_mul,norm_mul,norm_pow]
  have k:‖(4:ℂ)‖ * ‖1-(α:ℂ)‖^3 ≤ (4:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) t (n:=3))
      (by norm_num:0≤(4:ℝ))
  exact mul_le_mul k ((norm_sum_le ..).trans (bd α ⟨ha.1.le,ha.2⟩)) (norm_nonneg _) (by norm_num)

theorem third_decay (law:ν=runOneLaw ∨ ν=runTwoLaw)
    {x:Fin n→Fin p→ℝ} (good:PathDamping (rawFeature p 4) a x) (ap:0<a) (z:RankPlane p):
    ‖thirdError ν x z‖ ≤
      4*(rowBill x*freqAmp z^12 * exp (-a*min (n:ℝ) (firstEnergy z))) :=
  third_price (fun _ ha=>mixed_decay law ha good ap z)

theorem third_free (law:ν=runOneLaw ∨ ν=runTwoLaw)
    (x:Fin n→Fin p→ℝ) (z:RankPlane p):
    ‖thirdError ν x z‖ ≤ 4*(rowBill x*freqAmp z^12) :=
  third_price (fun _ ha=>mixed_price law ha x z)

theorem third_integrable (law:ν=runOneLaw ∨ ν=runTwoLaw)
    (x:Fin n→Fin p→ℝ) {μ:Measure (RankPlane p)} {g:RankPlane p→ℂ} (gm:Measurable g)
    (gi:Integrable (fun z=>‖g z‖*freqAmp z^12) μ) :
    Integrable (fun z=>g z*thirdError ν x z) μ ∧
    (∫z, ‖g z*thirdError ν x z‖ ∂μ) ≤ 4*rowBill x * (∫z,‖g z‖*freqAmp z^12 ∂μ):=by
  have bd(z:RankPlane p):‖g z*thirdError ν x z‖ ≤ 4*rowBill x*(‖g z‖*freqAmp z^12):=by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (third_free law x z) (norm_nonneg _)).trans_eq (by ring)
  have i : Integrable (fun z=>g z*thirdError ν x z) μ :=
    (gi.const_mul (4*rowBill x)).mono'
      (gm.mul (third_continuous ν x).measurable).aestronglyMeasurable (ae_of_all _ bd)
  exact ⟨i,(integral_mono i.norm (gi.const_mul _) bd).trans_eq (integral_const_mul ..)⟩
end SelfNormalized.TwoRunBounds
end
