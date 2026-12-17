import SelfNormalized.Section835Independent
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ}

/-- A fourth moment suffices when the row score is a quadratic. -/
theorem damped (t : ℝ) : exp (t - t^2) ≤ 1 + t + t^2 := by
  by_cases h : |t| ≤ 1
  · have a := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le h)
    exact (exp_le_exp.mpr (sub_le_self t (sq_nonneg t))).trans (by linarith)
  have a : 1 < t^2 := by
    have w := lt_of_not_ge h
    nlinarith [sq_abs t]
  have b : |t| ≤ t^2 := by nlinarith [sq_abs t]
  have d : t - t^2 ≤ 0 := sub_nonpos.mpr ((le_abs_self _).trans b)
  exact (exp_le_one_iff.mpr d).trans (by linarith [(abs_le.mp b).1])

theorem damped_one (P : ProbabilityMeasure Ω) (f : Ω → ℝ)
    (fm : Measurable f) (fi : Integrable f (P:Measure Ω))
    (sq : Integrable (fun z => f z ^ 2) (P:Measure Ω))
    (zero : (∫ z,f z ∂(P:Measure Ω)) = 0)
    (cap : (∫ z,f z ^ 2 ∂(P:Measure Ω)) ≤ M) (s : ℝ) :
    Integrable (fun z => exp (s*f z-(s*f z)^2)) (P:Measure Ω) ∧
    (∫ z,exp (s*f z-(s*f z)^2) ∂(P:Measure Ω)) ≤ exp (s^2*M) := by
  let μ := (P:Measure Ω)
  have h : Integrable (fun z => 1+s*f z) μ := (integrable_const _).add (fi.const_mul s)
  have i : Integrable (fun z => 1+s*f z+s^2*(f z)^2) μ := h.add (sq.const_mul (s^2))
  have b (z) : exp (s*f z-(s*f z)^2) ≤ 1+s*f z+s^2*(f z)^2 := by
    simpa only [mul_pow] using damped (s*f z)
  have j : Integrable (fun z => exp (s*f z-(s*f z)^2)) μ := by
    refine i.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact b z
  refine ⟨j,(integral_mono j i b).trans ?_⟩
  change (∫ z, f z ∂μ) = 0 at zero
  rw [integral_add h (sq.const_mul _),integral_add (integrable_const _) (fi.const_mul _),
    integral_const_mul,integral_const_mul,zero,mul_zero,add_zero,integral_const,
    measureReal_univ_eq_one,one_smul,add_comm]
  exact (add_le_add (mul_le_mul_of_nonneg_left cap (sq_nonneg s)) le_rfl).trans (add_one_le_exp _)

theorem damped_sum (P : ProbabilityMeasure Ω) (f : Ω → ℝ)
    (fm : Measurable f) (fi : Integrable f (P:Measure Ω))
    (sq : Integrable (fun z => f z ^ 2) (P:Measure Ω))
    (zero : (∫ z,f z ∂(P:Measure Ω)) = 0)
    (cap : (∫ z,f z ^ 2 ∂(P:Measure Ω)) ≤ M) (s d : ℝ) :
    (sample P n).real {x | d ≤ s*(∑ i,f (x i))-s^2*((∑ i,f (x i)^2)+n*M)}
      ≤ exp (-d) := by
  let T := fun x : Fin n → Ω => ∑ i, (s*f (x i)-(s*f (x i))^2)
  let S := sample P n
  have prod : mgf T S 1 = ∏ _i : Fin n, ∫ z, exp (s*f z-(s*f z)^2) ∂(P:Measure Ω) := by
    let ms : ∀ _ : Fin n, MeasureSpace Ω := fun _ => ⟨(P:Measure Ω)⟩
    let sf : ∀ i, SigmaFinite (ms i).volume := fun _ => inferInstanceAs (SigmaFinite (P:Measure Ω))
    simp only [mgf,T,one_mul,Real.exp_sum]
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Ω)
      (fun _ z => exp (s*f z-(s*f z)^2)) ms sf
  have u := damped_one P f fm fi sq zero cap s
  have bd : mgf T S 1 ≤ exp ((n:ℝ)*(s^2*M)) := by
    rw [prod,Real.exp_nat_mul,prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_exp_pos u.1).le u.2 n
  have int : Integrable (fun x => exp (1*T x)) S := by
    apply mgf_pos_iff.mp
    rw [prod]
    exact prod_pos fun _ _ => integral_exp_pos u.1
  have a := (measure_ge_le_exp_mul_mgf (μ:=S) (X:=T) (d+n*(s^2*M)) zero_le_one int).trans
    (mul_le_mul_of_nonneg_left bd (exp_nonneg _))
  rw [←exp_add,show -(1:ℝ)*(d+n*(s^2*M))+n*(s^2*M) = -d by ring] at a
  refine (measureReal_mono ?_).trans a
  intro x hx
  change d ≤ _ - _ at hx
  change d+_ ≤ T x
  unfold T
  simp only [mul_pow, sum_sub_distrib, ←mul_sum]
  linarith only [hx]

#print axioms damped_sum
end OrdinaryWildThreeHalves.Calibration.Endpoints
