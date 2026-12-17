import HD44.GaussianProjection
import HD44.RDensityEnergy
import HD44.ChartOrthants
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

def spatial (x y : ι → ℝ) := ∏ i, gaussianPDFReal (x i) 1 (y i)

open Set
private theorem spatial_nonneg  (x y:(ι → ℝ)) : 0≤spatial x y :=
  Finset.prod_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _)
private theorem integrable_spatial  (x:(ι → ℝ)) : Integrable (spatial x) := by
  exact Integrable.fintype_prod (fun i=>integrable_gaussianPDFReal (x i) 1)

theorem spatial_formula  (x y:(ι → ℝ)) : spatial x y =
    (Real.sqrt (2*Real.pi))⁻¹^Fintype.card ι*Real.exp (-(∑ i,(x i-y i)*(x i-y i))/2) := by
  unfold spatial
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,←Real.exp_sum,Pi.sub_apply]
  congr 2
  rw [←Finset.sum_neg_distrib,Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring

private theorem box_formula  (x:(ι → ℝ)) (A:ι→Set ℝ) (hA:∀j,MeasurableSet (A j)) :
    (∫ y in univ.pi A,spatial x y) = ∏ j, (gaussianReal (x j) 1).real (A j) := by
  rw [←integral_indicator (MeasurableSet.univ_pi hA)]
  have e (y:(ι → ℝ)) : (univ.pi A).indicator (spatial x) y =
      ∏ j,(A j).indicator (gaussianPDFReal (x j) 1) (y j) := by
    classical
    by_cases hy:y∈univ.pi A
    · rw [indicator_of_mem hy];unfold spatial;apply Finset.prod_congr rfl;intro j _
      rw [indicator_of_mem (hy j (mem_univ _))]
    · rw [indicator_of_not_mem hy]
      have bad:∃ j, y j∉A j := by simpa [Set.mem_univ_pi] using hy
      obtain ⟨i,hi⟩:=bad
      symm;exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl;intro j hj
  rw [integral_indicator (hA j),measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg (fun z=>gaussianPDFReal_nonneg _ _ _))]

/-- Exact Lebesgue density of the smoothing law for each observed vector. -/
theorem actual_noise_density  (x:(ι → ℝ)) :
    (volume :Measure ((ι → ℝ))).withDensity (fun y=>ENNReal.ofReal (spatial x y)) =
      Measure.pi (fun j=>gaussianReal (x j) 1) := by
  symm;apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ←ofReal_integral_eq_lintegral_ofReal (integrable_spatial x).integrableOn
      (ae_of_all _ (spatial_nonneg x)),box_formula x A hA]
  simp only [measureReal_def]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
  apply Finset.prod_congr rfl;intro i _
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)


theorem integral_weight (E : Set (ι → ℝ)) (h : MeasurableSet E) :
    (∫ x in E, exp (-(∑ i,x i^2)/2)) = (√(2*Real.pi))^Fintype.card ι * (stdPi ι).real E := by
  have p : 0 < √(2*Real.pi) := by positivity
  have e : stdPi ι = (volume : Measure (ι → ℝ)).withDensity
      (fun y => ENNReal.ofReal (spatial 0 y)) :=
    (actual_noise_density 0).symm
  rw [measureReal_def,e,withDensity_apply _ h,← ofReal_integral_eq_lintegral_ofReal
    (integrable_spatial 0).integrableOn (ae_of_all _ (spatial_nonneg 0)),
    ENNReal.toReal_ofReal (integral_nonneg (spatial_nonneg _)),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [spatial_formula,←mul_assoc,←mul_pow,mul_inv_cancel₀ p.ne',one_pow,one_mul]
  simp [sq]

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
