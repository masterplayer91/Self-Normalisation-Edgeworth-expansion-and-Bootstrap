/-
  Exceedance-count generating function for a general Gaussian vector `X = A g` with unit
  variances and spectral bound `K`, at per-coordinate thresholds: if `P(∀ j, Xⱼ ≤ thrⱼ) ≥ η`, then
  `E (1+z)^{#{j : thrⱼ < Xⱼ}} ≤ exp(((1+z)^K − 1) log(1/η))` (`gauss_count_mgf`).
  This is Theorem 4.1's `central_gaussian_intersection_sum` with the population law replaced by
  the law of `X` itself (so no data class is needed) and with free thresholds.
-/
import SelfNormalized.Section812GaussMom

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open WildCountSupport.Specification (standardRows spectralBounds correl)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation gaussianWeight violations)
open WildCountSupport.ProjectionSummation (countMoment_integral countHolder_estimate)

variable {p : ℕ}

theorem coord_prod_integrable (a b : Fin p) :
    Integrable (fun g : Fin p → ℝ => g a * g b) (stdPi (Fin p)) := by
  refine ((coord_pow_integrable a 2).add (coord_pow_integrable b 2)).mono'
    ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|g a| - |g b|), sq_abs (g a), sq_abs (g b)]

theorem corrObs_measurable (A : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (correlatedObservation A) := by
  unfold correlatedObservation; fun_prop

/-- The law of `A g`. -/
def gaussLaw (A : Matrix (Fin p) (Fin p) ℝ) : ProbabilityMeasure (Fin p → ℝ) :=
  ⟨(stdPi (Fin p)).map (correlatedObservation A),
    isProbabilityMeasure_map (corrObs_measurable A).aemeasurable⟩

theorem gaussLaw_integral (A : Matrix (Fin p) (Fin p) ℝ) (f : (Fin p → ℝ) → ℝ)
    (hf : Continuous f) :
    ∫ x, f x ∂((gaussLaw A : ProbabilityMeasure (Fin p → ℝ)) : Measure (Fin p → ℝ)) =
      ∫ g, f (correlatedObservation A g) ∂(stdPi (Fin p)) := by
  change ∫ x, f x ∂((stdPi (Fin p)).map (correlatedObservation A)) = _
  rw [integral_map (corrObs_measurable A).aemeasurable hf.aestronglyMeasurable]

theorem gaussLaw_correl (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    correl (gaussLaw A) i j = ∑ l, A i l * A j l := by
  classical
  unfold correl
  rw [gaussLaw_integral A (fun x => x i * x j) (by fun_prop)]
  simp only [correlatedObservation]
  have e : (fun g : Fin p → ℝ => (∑ l, A i l * g l) * (∑ m, A j m * g m)) =
      fun g => ∑ l, ∑ m, (A i l * A j m) * (g l * g m) := by
    funext g; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => by ring
  rw [e, integral_finset_sum _ fun l _ => integrable_finset_sum _ fun m _ =>
    (coord_prod_integrable l m).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finset_sum _ fun m _ => (coord_prod_integrable l m).const_mul _]
  simp_rw [integral_const_mul, coord_mom2]
  simp

theorem gaussLaw_mean (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    ∫ x, x j ∂((gaussLaw A : ProbabilityMeasure (Fin p → ℝ)) : Measure (Fin p → ℝ)) = 0 := by
  rw [gaussLaw_integral A (fun x => x j) (by fun_prop)]
  simp only [correlatedObservation]
  have hi : ∀ l, Integrable (fun g : Fin p → ℝ => A j l * g l) (stdPi (Fin p)) := fun l =>
    ((coord_pow_integrable l 1).const_mul (A j l)).congr
      (Filter.Eventually.of_forall fun g => by simp)
  rw [integral_finset_sum _ fun l _ => hi l]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul]
  have : ∫ g : Fin p → ℝ, g l ∂(stdPi (Fin p)) = 0 := by
    rw [coord_integral l (fun x => x) measurable_id.aestronglyMeasurable, gauss_mean]
  rw [this, mul_zero]

/-- **Exceedance-count generating function** for a unit-variance Gaussian vector. -/
theorem gauss_count_mgf (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {K z η : ℝ}
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ K * ∑ j, u j ^ 2)
    (Kp : 0 < K) (zp : 0 ≤ z) (ep : 0 < η) (thr : Fin (p + 1) → ℝ)
    (central : η ≤ (standardArray (p + 1)).real {g | ∀ j, correlatedObservation A g j ≤ thr j}) :
    ∫ g, (1 + z) ^ (univ.filter (fun j => thr j < correlatedObservation A g j)).card
        ∂(standardArray (p + 1)) ≤ exp (((1 + z) ^ K - 1) * (-log η)) := by
  classical
  let I : Fin (p + 1) → Set ℝ := fun j => Iic (thr j)
  let G := gaussianWeight A I
  let X := correlatedObservation A
  let N := fun g => violations I (X g)
  let μ := standardArray (p + 1)
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have xm : Measurable X := corrObs_measurable A
  have fac : ∀ i j, (∑ l, A i l * A j l) = correl (gaussLaw A) i j :=
    fun i j => (gaussLaw_correl A i j).symm
  have row : standardRows (gaussLaw A) := fun j => ⟨gaussLaw_mean A j, by
    rw [gaussLaw_correl]; simp only [← sq]; exact hunit j⟩
  have sp : spectralBounds (gaussLaw A) 0 K := fun u => by
    have e : (∑ i, ∑ j, u i * correl (gaussLaw A) i j * u j) = ∑ l, (∑ j, u j * A j l) ^ 2 := by
      simp_rw [gaussLaw_correl]
      have r : ∀ l, (∑ j, u j * A j l) ^ 2 = ∑ i, ∑ j, u i * A i l * (u j * A j l) := fun l => by
        rw [sq, Finset.sum_mul_sum]
      simp_rw [r]
      have q : ∀ i j, u i * (∑ l, A i l * A j l) * u j = ∑ l, u i * A i l * (u j * A j l) :=
        fun i j => by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      simp_rw [q]
      calc ∑ i, ∑ j, ∑ l, u i * A i l * (u j * A j l)
          = ∑ i, ∑ l, ∑ j, u i * A i l * (u j * A j l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [e]
    exact ⟨by rw [zero_mul]; positivity, hspec u⟩
  have hh := WildCountSupport.GaussianCountClosure.countHolder_intervals (gaussLaw A) A Kp row sp
    fac I (fun _ => Set.ordConnected_Iic) (fun _ => measurableSet_Iic)
  have m (T) : MeasurableSet (N ⁻¹' {T}) :=
    (WildCountSupport.PopulationAssembly.measurable_pattern I (fun _ => measurableSet_Iic) T).preimage xm
  have sub (j : Fin (p + 1)) : 0 ≤ WildCountSupport.RectangleSieve.intersection G {j} ∧
      WildCountSupport.RectangleSieve.intersection G {j} ≤ 1 := by
    change 0 ≤ WildCountSupport.RectangleSieve.intersection
      (WildCountSupport.RectangleSieve.atoms μ N) {j} ∧ _
    rw [WildCountSupport.RectangleSieve.atoms_intersection μ N m]
    constructor
    · exact measureReal_nonneg
    · change WildCountSupport.RectangleSieve.intersection
        (WildCountSupport.RectangleSieve.atoms μ N) {j} ≤ _
      rw [WildCountSupport.RectangleSieve.atoms_intersection μ N m]; exact measureReal_le_one
  have zeroG : G ∅ = μ.real {g | ∀ j, correlatedObservation A g j ≤ thr j} := by
    change μ.real (N ⁻¹' {∅}) = μ.real _
    congr 1; ext g
    change (violations I (X g) = ∅) ↔ ∀ j, X g j ≤ thr j
    simp [violations, WildCountSupport.ProjectionSummation.exitPattern, I, Finset.filter_eq_empty_iff]
  have keep : exp (-(4 * (-log η / 4))) ≤ G ∅ := by
    rw [zeroG, show -(4 * (-log η / 4)) = log η by ring, Real.exp_log ep]; exact central
  have est := countHolder_estimate G _ K (-log η / 4) z Kp sub zp keep hh
  have count := countMoment_integral μ N m z
  have eqN (g) : N g = univ.filter (fun j => thr j < X g j) := by
    ext j; simp [N, violations, WildCountSupport.ProjectionSummation.exitPattern, I]
  have : ∫ g, (1 + z) ^ (univ.filter (fun j => thr j < correlatedObservation A g j)).card ∂μ =
      ∫ g, (1 + z) ^ (N g).card ∂μ := by simp_rw [eqN]; rfl
  rw [this, ← count]
  exact est.trans_eq (by congr 1; ring)

end Section811
end OrdinaryWildThreeHalves
