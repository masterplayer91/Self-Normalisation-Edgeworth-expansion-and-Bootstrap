import EndpointLaplace

/-! Exponentially small probability of a deficient denominator, uniformly
in how many of the rows have already been replaced. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient Real MeasureTheory Finset Filter
open scoped BigOperators

def columnEnergy {p n : ℕ} (i : ℕ) (j : Fin p) (x : Rows n p) :=
  ∑ k : Fin n, if k.val < i then (x k j)^2 else 1

def samples {p : ℕ} (P : RowLaw p) (n : ℕ) :=
  Measure.pi fun _ : Fin n => (clippedLaw P (√(n:ℝ)) : Measure (Vec p))

instance samples_prob {p : ℕ} (P : RowLaw p) (n : ℕ) : IsProbabilityMeasure (samples P n) := by
  letI : IsProbabilityMeasure (clippedLaw P (√(n:ℝ)) : Measure (Vec p)) := (clippedLaw P _).2
  exact Measure.pi.instIsProbabilityMeasure _

theorem denominator_lower_tail {p n : ℕ} {q M L : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M)
    (eL : L = 4*(1+M)) (lt : L ≤ √(n:ℝ)) (P : RowLaw p)
    (std : standardRows P) (mom : momentBound P q M) (i : ℕ) (j : Fin p) :
    (samples P n).real {x | columnEnergy i j x < (n:ℝ)/2} ≤
      exp (-((L^2)⁻¹/4)*(n:ℝ)) := by
  let μ := (clippedLaw P (√(n:ℝ)) : Measure (Vec p))
  letI : IsProbabilityMeasure μ := (clippedLaw P _).2
  let t := (L^2)⁻¹
  have tp : 0 < t := by
    have : 0 < L := by linarith
    unfold t; positivity
  let g : Fin n → Vec p → ℝ := fun k x => exp (-t * (if k.val < i then (x j)^2 else 1))
  let f := fun x : Rows n p => exp (-t * columnEnergy i j x)
  have row (k : Fin n) : Integrable (g k) μ ∧ (∫ x, g k x ∂μ) ≤ exp (-t*(3/4)) := by
    by_cases e : k.val < i
    · simpa only [g, if_pos e] using clipped_laplace q3 m0 eL lt P std mom j
    · simp only [g, if_neg e, mul_one]
      refine ⟨integrable_const _,?_⟩
      rw [integral_const, measureReal_univ_eq_one, one_smul]
      exact exp_le_exp.mpr (by linarith)
  have iden (x : Rows n p) : f x = ∏ k, g k (x k) := by
    simp only [f, columnEnergy, Finset.mul_sum, Real.exp_sum, g]
  have fi : Integrable f (samples P n) := by
    have fm : Measurable f := by
      apply Measurable.exp
      apply measurable_const.mul
      apply Finset.measurable_sum; intro k _
      by_cases h : k.val < i <;> simp only [h, if_true, if_false, not_false_eq_true] <;> fun_prop
    apply (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith : -t ≤ 0)
    exact sum_nonneg fun _ _ => by split <;> positivity
  have mgf : (∫ x, f x ∂(samples P n)) ≤ exp ((n:ℝ)*(-t*(3/4))) := by
    let ms : (k : Fin n) → MeasureSpace (Vec p) := fun _ => ⟨μ⟩
    simp_rw [iden]
    apply (@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Vec p) g ms
      (fun _ => inferInstanceAs (SigmaFinite μ))).trans_le
    change (∏ k, ∫ x, g k x ∂μ) ≤ _
    apply (prod_le_prod (fun k _ => integral_nonneg (μ:=μ) (fun _ => (exp_pos _).le))
      (fun k _ => (row k).2)).trans_eq
    rw [prod_const, card_univ, Fintype.card_fin, Real.exp_nat_mul]
  let u := exp (-t*((n:ℝ)/2))
  have sub : {x : Rows n p | columnEnergy i j x < (n:ℝ)/2} ⊆ {x | u ≤ f x} :=
    fun _ h => exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt h) (neg_nonpos.mpr tp.le))
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => (exp_pos _).le)) fi u
  apply (measureReal_mono sub).trans
  apply le_of_mul_le_mul_left _ (show 0 < u from exp_pos _)
  apply (mark.trans mgf).trans_eq
  unfold u; rw [← exp_add]
  change exp ((n:ℝ)*(-t*(3/4))) = exp (-t*((n:ℝ)/2) + -(t/4)*n)
  congr 1; ring

def badColumns {n p : ℕ} (i : ℕ) : Set (Rows n p) :=
  ⋃ j ∈ (univ : Finset (Fin p)), {x | columnEnergy i j x < (n:ℝ)/2}

theorem bad_columns_uniform {p n : ℕ} {q M L : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M)
    (eL : L = 4*(1+M)) (lt : L ≤ √(n:ℝ)) (P : RowLaw p)
    (std : standardRows P) (mom : momentBound P q M) (i : ℕ) :
    (samples P n).real (badColumns i) ≤ (p:ℝ)*exp (-((L^2)⁻¹/4)*(n:ℝ)) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum (fun j _ => denominator_lower_tail q3 m0 eL lt P std mom i j)).trans_eq
  simp
end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.bad_columns_uniform
