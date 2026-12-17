import HD44.RBlockRescaleDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] [NeZero n] {I : Finset (Fin p)} {b M κ : ℝ}
variable {D : Rows p p} {P : RowLaw p}

theorem gram_scaled (a : ℝ) (D : Rows p p) (i j : Fin p) :
    gram (a • D) i j = a^2 * gram D i j := by
  simp only [gram,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

theorem rescaled_gram (n : ℕ) (D : Rows p p) (i j : Fin p) :
    gram (rescaled n D) i j = ((p:ℝ)/(n:ℝ))*gram D i j := by
  rw [rescaled,gram_scaled,Real.sq_sqrt (by positivity)]

theorem scaled_norm {a : ℝ} (ha : 0 < a) (D : Rows p p) (j : Fin p) :
    columnNorm (a • D) j = a * columnNorm D j := by
  rw [norm_gram,gram_scaled,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,norm_gram]

theorem hits_scale {a : ℝ} (ha : 0 < a) (D : Rows p p) (r : ℝ) :
    hits (a • D) r = hits D r := by
  have e (j : Fin p) (z : Vec p) : linCol (a • D) j z = linCol D j z := by
    rw [linCol,linCol,scaled_norm ha]
    have h : (∑ i, z i * (a • D) i j) = a * ∑ i,z i*D i j := by
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    rw [h,mul_div_mul_left _ _ ha.ne']
  funext I
  simp only [hits,e]

end HD44.Six.Counts.SparseRank.TrialPoly
