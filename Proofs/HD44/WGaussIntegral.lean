import HD44.WGaussProject
import HD44.WGaussFactor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}

open Matrix
open Uniform.Cubic (On extendI)
open scoped Matrix
open Winner (freq)
variable [NeZero n] [NeZero p] {s t θ : Vec p} {ι ν : Type} [Fintype ι] [Fintype ν]

namespace Gauss


variable [DecidableEq ι] {R : Matrix ι ι ℝ} {e : (ι → ℝ) → ℝ}

theorem energy_meas (ru : IsUnit R) (h : ∀ z,e (R *ᵥ z) = ∑ i,z i^2) :
    Measurable e := by
  have i : Measurable R⁻¹.mulVec :=
    (Matrix.toLin' R⁻¹).continuous_of_finiteDimensional.measurable
  have r : e = fun x => ∑ j,(R⁻¹ *ᵥ x) j ^ 2 := by
    funext x
    rw [←h,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ru),one_mulVec]
  rw [r]
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp i).pow_const _

theorem transported (ru : IsUnit R) (h : ∀ z,e (R *ᵥ z) = ∑ i,z i^2)
    {S : Set (ι → ℝ)} (ms : MeasurableSet S) :
    (∫ x in S, exp (-e x/2)) =
      |R.det| * (√(2*Real.pi))^Fintype.card ι * (stdPi ι).real {z | R *ᵥ z ∈ S} := by
  let f := S.indicator fun x => exp (-e x/2)
  have d : R.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp ru).ne_zero
  have hm : Measurable R.mulVec :=
    (Matrix.toLin' R).continuous_of_finiteDimensional.measurable
  have m : Measurable f := (((energy_meas ru h).neg.div_const 2).exp).indicator ms
  have v := integral_map (μ := (volume : Measure (ι → ℝ))) (φ := Matrix.toLin' R)
    hm.aemeasurable m.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi d,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,abs_inv] at v
  have ms' : MeasurableSet {z | R *ᵥ z ∈ S} := ms.preimage hm
  have eq : (∫ x, f (Matrix.toLin' R x)) =
      (√(2*Real.pi))^Fintype.card ι * (stdPi ι).real {z | R *ᵥ z ∈ S} := by
    rw [← integral_weight _ ms',← integral_indicator ms']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : R *ᵥ x ∈ S <;> simp [f,hx,h]
  rw [eq] at v
  rw [←integral_indicator ms,mul_assoc,←v,mul_inv_cancel_left₀ (abs_ne_zero.mpr d)]

theorem weight_integrable (ru : IsUnit R) (h : ∀ z,e (R *ᵥ z) = ∑ i,z i^2) :
    Integrable (fun x => exp (-e x/2)) volume := by
  have d : R.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp ru).ne_zero
  have hn := transported ru h MeasurableSet.univ
  simp only [setIntegral_univ,Set.mem_univ,Set.setOf_true,measureReal_univ_eq_one,mul_one] at hn
  by_contra bad
  rw [integral_undef bad] at hn
  exact (show 0 < |R.det| * (√(2*Real.pi))^Fintype.card ι by positivity).ne hn

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
