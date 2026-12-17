import HD44.WBase
import HD44.WXGaussian
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}
namespace Gauss
variable {ι ν : Type} [Fintype ι] [Fintype ν]

theorem density_cf (c : ι → ℝ) :
    (∫ z : ι → ℝ,(exp (-(∑ i,z i^2)/2):ℂ) *
      Complex.exp (((∑ i,c i*z i : ℝ) : ℂ)*Complex.I)) =
      ((√(2*Real.pi)^Fintype.card ι : ℝ) : ℂ) * (exp (-(∑ i,c i^2)/2) : ℂ) := by
  have ms : Measurable (fun z : ι → ℝ => ENNReal.ofReal (spatial 0 z)) := by
    unfold spatial
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have e : stdPi ι = volume.withDensity (fun z : ι → ℝ => ENNReal.ofReal (spatial 0 z)) :=
    (actual_noise_density 0).symm
  have h : (exp (-(∑ i,c i^2)/2) : ℂ) =
      ∫ z, Complex.exp (((∑ i,c i*z i : ℝ) : ℂ)*Complex.I) ∂stdPi ι := by
    rw [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
    exact (pi_gauss_cf c).symm
  rw [h,e, integral_withDensity_eq_integral_toReal_smul ms
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have nn : 0 ≤ spatial 0 z := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  have hp : 0 < √(2*Real.pi) := by positivity
  simp only [ENNReal.toReal_ofReal nn,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul]
  rw [spatial_formula,←mul_assoc,←mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]
  simp [sq]

theorem complex_transport [DecidableEq ι] {Q : Matrix ι ι ℝ} (qu : IsUnit Q)
    (f : (ι → ℝ) → ℂ) (mf : Measurable f) :
    (∫ v,f v) = ((|Q.det|:ℝ):ℂ) * ∫ z, f (Q *ᵥ z) := by
  have d : Q.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp qu).ne_zero
  have hm : Measurable Q.mulVec :=
    (Matrix.toLin' Q).continuous_of_finiteDimensional.measurable
  have v := integral_map (μ := (volume : Measure (ι → ℝ))) (φ := Matrix.toLin' Q)
    hm.aemeasurable mf.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi d,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),Complex.real_smul,abs_inv,Complex.ofReal_inv] at v
  erw [←v,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr d))]

theorem frequency_cf [DecidableEq ι] {R : Matrix ι ι ℝ} {A : Matrix ι ν ℝ}
    (ru : IsUnit R) (eq : R * Rᵀ = A * Aᵀ) (c : ι → ℝ) :
    (∫ v : ι → ℝ,(exp (-(∑ l,(∑ j,A j l * v j)^2)/2):ℂ) *
      Complex.exp (((∑ j,v j * (R *ᵥ c) j : ℝ):ℂ) * Complex.I)) =
    ((∫ v : ι → ℝ,exp (-(∑ l,(∑ j,A j l * v j)^2)/2) : ℝ):ℂ) *
      (exp (-(∑ i,c i^2)/2):ℂ) := by
  let e := fun v : ι → ℝ => ∑ l,(∑ j,A j l * v j)^2
  let f := fun v : ι → ℝ => (exp (-e v/2):ℂ) *
    Complex.exp (((∑ j,v j * (R *ᵥ c) j : ℝ):ℂ) * Complex.I)
  have mf : Measurable f := by unfold f e; fun_prop
  have dr : IsUnit Rᵀ.det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp ru
  have ri : IsUnit (Rᵀ)⁻¹ := (isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ dr)
  have en (z : ι → ℝ) : e ((Rᵀ)⁻¹ *ᵥ z) = ∑ i,z i^2 := by
    unfold e
    rw [frequency_energy,←eq,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,
      mulVec_mulVec,mul_nonsing_inv _ dr,one_mulVec]
    simp only [dotProduct,pow_two]
  have phase (z : ι → ℝ) : (∑ j, ((Rᵀ)⁻¹ *ᵥ z) j * (R *ᵥ c) j) = ∑ j, c j * z j := by
    change ((Rᵀ)⁻¹ *ᵥ z) ⬝ᵥ (R *ᵥ c) = c ⬝ᵥ z
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,mul_nonsing_inv _ dr,one_mulVec,
      dotProduct_comm]
  have t := transported ri en MeasurableSet.univ
  simp only [setIntegral_univ,Set.mem_univ,Set.setOf_true,measureReal_univ_eq_one,mul_one] at t
  change (∫ v, f v) = ((∫ v,exp (-e v/2) : ℝ):ℂ) * _
  rw [complex_transport ri f mf,t,Complex.ofReal_mul,mul_assoc,←density_cf c]
  simp only [f,en,phase]

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
