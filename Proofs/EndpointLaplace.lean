import EndpointOne
/-! Lower-tail control for all hybrid denominators. The argument uses
only the second-moment normalization and marginal q moments with q ≥ 3. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments EndpointVariance OperatorCylinder RowCoefficient
  Real MeasureTheory Finset Filter
open scoped BigOperators

private theorem exp_sq_bound {L τ q : ℝ} (L1 : 1 ≤ L) (lt : L ≤ τ) (q3 : 3 ≤ q) (x : ℝ) :
    exp (-((L^2)⁻¹) * (truncate τ x)^2) ≤
      1 - (L^2)⁻¹ * x^2 + ((L^2)⁻¹ / L) * (1 + |x|^q) := by
  have lp : 0 < L := by linarith
  have cubic : |x|^3 ≤ 1 + |x|^q := by
    by_cases h : |x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans
        (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _))
    · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num; exact q3)
  by_cases h : |x| ≤ L
  · rw [truncate, if_pos (h.trans lt)]
    have z : |-(L^2)⁻¹ * x^2| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (L^2)⁻¹),
        abs_of_nonneg (sq_nonneg _), inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le z)).2
    have e : (-(L^2)⁻¹*x^2)^2 ≤ ((L^2)⁻¹ / L) * (1 + |x|^q) := by
      have r : x^4 ≤ L*(1 + |x|^q) := by
        have b := mul_le_mul h cubic (pow_nonneg (abs_nonneg _) _) lp.le
        rw [← pow_succ' (|x|) 3] at b
        rw [show |x|^4 = x^4 by rw [show (4:ℕ)=2*2 by rfl, pow_mul, sq_abs, pow_mul]] at b
        exact b
      calc
        _ = ((L^2)⁻¹)^2 * x^4 := by ring
        _ ≤ ((L^2)⁻¹)^2 * (L*(1+|x|^q)) := mul_le_mul_of_nonneg_left r (sq_nonneg _)
        _ = _ := by field_simp; ring
    linarith
  · have hi := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity : 0 ≤ (L^2)⁻¹))
        (sq_nonneg (truncate τ x)))
    apply hi.trans
    have e : (L^2)⁻¹*x^2 ≤ (L^2)⁻¹/L * (1 + |x|^q) := by
      have r : L*x^2 ≤ 1 + |x|^q := by
        apply le_trans _ cubic
        rw [pow_succ' (|x|) 2, sq_abs]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg _)
      calc
        _ = (L^2)⁻¹/L * (L*x^2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)
    linarith

theorem clipped_laplace {p : ℕ} {q M τ L : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M)
    (eL : L = 4*(1+M)) (lt : L ≤ τ) (P : RowLaw p)
    (std : standardRows P) (mom : momentBound P q M) (j : Fin p) :
    let μ := (clippedLaw P τ : Measure (Vec p))
    let f : Vec p → ℝ := fun x => exp (-((L^2)⁻¹) * (x j)^2)
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ exp (-(L^2)⁻¹ * (3/4)) := by
  intro μ f
  have L1 : 1 ≤ L := by linarith
  have lp : 0 < L := by linarith
  have mf : Measurable f := by dsimp [f]; fun_prop
  have fi (ν : Measure (Vec p)) [IsProbabilityMeasure ν] : Integrable f ν := by
    apply (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  letI : IsProbabilityMeasure μ := (clippedLaw P τ).2
  refine ⟨fi μ,?_⟩
  let ν : Measure (Vec p) := P
  have cutm : Measurable (cutVec (p:=p) τ) := by
    apply measurable_pi_lambda; intro i
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply i)
  have sq : (∫ x, (x j)^2 ∂ν) = 1 := by
    simpa only [correl, pow_two, ν] using (std j).2
  have si : Integrable (fun x => (x j)^2) ν := by
    by_contra h
    rw [integral_undef h] at sq
    norm_num at sq
  change (∫ x, f x ∂ν.map (cutVec τ)) ≤ _
  have ic : Integrable (fun x => f (cutVec τ x)) ν :=
    (fi μ).comp_measurable cutm
  rw [integral_map cutm.aemeasurable mf.aestronglyMeasurable]
  let g := fun x : Vec p => 1 - (L^2)⁻¹*(x j)^2 + (L^2)⁻¹/L*(1+|x j|^q)
  have gi : Integrable g ν := ((integrable_const _).sub (si.const_mul _)).add
    (((integrable_const _).add (mom j).1).const_mul _)
  apply (integral_mono ic gi (fun x => exp_sq_bound L1 lt q3 (x j))).trans
  unfold g
  have im : Integrable (fun x => 1 - (L^2)⁻¹*(x j)^2) ν :=
    (integrable_const (1:ℝ)).sub (si.const_mul _)
  have iq : Integrable (fun x => (L^2)⁻¹/L*(1+|x j|^q)) ν :=
    ((integrable_const (1:ℝ)).add (mom j).1).const_mul _
  rw [integral_add im iq,
    integral_sub (integrable_const _) (si.const_mul _), integral_const_mul, sq,
    integral_const_mul, integral_add (integrable_const _) (mom j).1]
  simp only [integral_const, measureReal_univ_eq_one, one_smul, mul_one]
  apply le_trans _ (Real.add_one_le_exp _)
  have eq : (L^2)⁻¹/L*(1+M) = (L^2)⁻¹/4 := by
    rw [show 1+M=L/4 by linarith]; field_simp; ring
  have h := mul_le_mul_of_nonneg_left (add_le_add_right (mom j).2 1)
    (show 0 ≤ (L^2)⁻¹/L by positivity)
  linarith

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.clipped_laplace
