import HD44.TrialPolyFactor
import HD44.TrialPolyDensity
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

variable {M N : Square n} {S : Set (Vec n)}

theorem quad (M : Square n) (z : Vec n) :
    Laplace.lin feature z (energy M) = (dot z z - dot (M *ᵥ z) (M *ᵥ z))/2 := by
  have e : (∑ i, ∑ j, z i * z j * (∑ l, M l i * M l j)) =
      dot (M *ᵥ z) (M *ᵥ z) := by
    simp only [mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    simp only [dot,Matrix.mulVec,dotProduct,sum_mul,mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [Laplace.lin_eval,Fintype.sum_prod_type,← e]
  simp [feature,energy,mul_div_assoc',← sum_div,mul_sub,sum_sub_distrib,
    mul_ite,dot]

theorem density_tilt (N : Square n) (z : Vec n) :
    spatial 0 z * exp (Laplace.lin feature z (energy N)) = spatial 0 (N *ᵥ z) := by
  have d (z : Vec n) : dot (0-z) (0-z) = dot z z := by simp [dot]
  rw [spatial_formula,spatial_formula,d,d,mul_assoc,← exp_add,quad]
  ring_nf

theorem gaussian_integral (f : Vec n → ℝ) :
    (∫ z,f z ∂freq n) = ∫ z,spatial 0 z * f z := by
  have ms : Measurable (fun z : Vec n => ENNReal.ofReal (spatial 0 z)) := by
    unfold spatial
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro i _
    exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have e : freq n = volume.withDensity (fun z : Vec n => ENNReal.ofReal (spatial 0 z)) :=
    (actual_noise_density 0).symm
  rw [e, integral_withDensity_eq_integral_toReal_smul ms
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have nn : 0 ≤ spatial 0 z := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  simp only [ENNReal.toReal_ofReal nn,smul_eq_mul]

theorem pot_repr (N : Square n) (S : Set (Vec n)) :
    pot S (energy N) = ∫ z, S.indicator (fun y => spatial 0 (N *ᵥ y)) z := by
  rw [pot,Laplace.transform,gaussian_integral]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ S <;> simp [Laplace.val,hz,density_tilt]

def transformed (S : Set (Vec n)) (M : Square n) :=
  (freq n).real {z | M *ᵥ z ∈ S}

theorem transported (hs : MeasurableSet S) (e : N*M = 1) :
    transformed S M = |M.det⁻¹| * pot S (energy N) := by
  let f : Vec n → ℝ := S.indicator fun y => spatial 0 (N *ᵥ y)
  have hm (A : Square n) : Measurable (fun z => A *ᵥ z) :=
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have mf : Measurable f := by
    apply Measurable.indicator _ hs
    refine Measurable.comp (g := spatial 0) (f := fun z => N *ᵥ z) ?_ (hm N)
    unfold spatial
    apply Finset.measurable_prod
    intro i _
    exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have h := integral_map (μ := (volume : Measure (Vec n))) (φ := Matrix.toLin' M)
    (hm M).aemeasurable mf.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (Matrix.det_ne_zero_of_left_inverse e),
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at h
  have me : MeasurableSet {z | M *ᵥ z ∈ S} := hs.preimage (hm M)
  rw [transformed,←integral_indicator_one me,gaussian_integral,pot_repr]
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : M *ᵥ z ∈ S <;>
    simp [f,Matrix.toLin'_apply,hz,Matrix.mulVec_mulVec,e]

theorem ratio (hs : MeasurableSet S) (e : N*M = 1) :
    transformed S M = pot S (energy N) / pot Set.univ (energy N) := by
  have u := transported MeasurableSet.univ e
  have t : transformed Set.univ M = 1 := by simp [transformed]
  rw [t] at u
  rw [transported hs e,eq_div_iff (right_ne_zero_of_mul_eq_one u.symm)]
  rw [mul_right_comm,← u,one_mul]

end HD44.Six.Counts.SparseRank.TrialPoly
