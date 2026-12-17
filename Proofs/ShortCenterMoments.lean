import ShortCenterMgf

/-! Polynomial weights of the horizontal shift remain bounded independently
of the sample size. This uses no moment beyond those in the row class. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

theorem norm_mgf_envelope (x : Vec p) :
    exp ‖x‖ ≤ 1 + ∑ j, (exp (x j) + exp (-x j)) := by
  have ns (j : Fin p) : 0 ≤ exp (x j) + exp (-x j) := by positivity
  by_cases h : ‖x‖ ≤ 0
  · exact (exp_le_one_iff.mpr h).trans (le_add_of_nonneg_right (sum_nonneg (fun j _ => ns j)))
  have hp : 0 < ‖x‖ := lt_of_not_ge h
  obtain ⟨j,eq⟩ : ∃ j, ‖x j‖ = ‖x‖ := by
    by_contra! bad
    exact (lt_irrefl _) ((pi_norm_lt_iff hp).mpr fun i =>
      lt_of_le_of_ne (norm_le_pi_norm x i) (bad i))
  rw [← eq,Real.norm_eq_abs]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply le_trans _ (single_le_sum (f:=fun j => exp (x j) + exp (-x j))
    (fun j _ => ns j) (mem_univ j))
  rcases le_total 0 (x j) with b|b
  · rw [abs_of_nonneg b]
    exact le_add_of_nonneg_right (by positivity)
  rw [abs_of_nonpos b]
  exact le_add_of_nonneg_left (by positivity)

def polyMgfBound (p D : ℕ) (L : ℝ) : ℝ :=
  (exp 1 * (D.factorial:ℝ)) * (1+p*(L+L))

theorem moment_of_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℕ) (X : Ω → Vec p) (m : Measurable X) {L : ℝ}
    (mgf : ∀ j : Fin p, ∀ a : ℝ, |a| = 1 →
      Integrable (fun x => exp (a*X x j)) μ ∧ (∫ x, exp (a*X x j) ∂μ) ≤ L) :
    Integrable (fun x => (1 + ‖X x‖)^D) μ ∧
    (∫ x, (1 + ‖X x‖)^D ∂μ) ≤ polyMgfBound p D L := by
  let Y := fun (j : Fin p) x => exp (X x j) + exp (-(X x j))
  let T := fun x => 1 + ∑ j, Y j x
  have pair (j : Fin p) : Integrable (Y j) μ ∧ (∫ x, Y j x ∂μ) ≤ L+L := by
    have h := mgf j 1 (by simp)
    have g := mgf j (-1) (by simp)
    simp only [one_mul] at h
    simp only [neg_one_mul] at g
    refine ⟨h.1.add g.1,?_⟩
    unfold Y
    rw [integral_add h.1 g.1]
    exact add_le_add h.2 g.2
  have si : Integrable T μ :=
    (integrable_const _).add (integrable_finset_sum _ (fun j _ => (pair j).1))
  have sb : (∫ x, T x ∂μ) ≤ 1+p*(L+L) := by
    unfold T
    rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun j _ => (pair j).1)),
      integral_const,measureReal_univ_eq_one,one_smul,integral_finset_sum _ (fun j _ => (pair j).1)]
    exact add_le_add le_rfl ((sum_le_sum fun j _ => (pair j).2).trans_eq (by simp [mul_add]))
  let C := exp 1 * (D.factorial:ℝ)
  have cp : 0 < C := by unfold C; positivity
  have dom (x : Ω) : (1 + ‖X x‖)^D ≤ C * T x := by
    have h := (div_le_iff₀ (by positivity : 0 < (D.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp (1 + ‖X x‖) (by positivity) D)
    rw [exp_add,mul_right_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_mgf_envelope _) cp.le)
  have fi : Integrable (fun x => (1 + ‖X x‖)^D) μ := by
    apply (si.const_mul C).mono' ((measurable_const.add m.norm).pow_const D).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+‖X x‖)^D)]
    exact dom x
  refine ⟨fi,(integral_mono fi (si.const_mul C) dom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left sb cp.le

theorem sample_moment (p D : ℕ) {q M : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n → ∀ P : RowLaw p,
      standardRows P → momentBound P q M →
      Integrable (fun x => (1 + ‖(samplePart k x).1‖)^D) (rawSample P n) ∧
      (∫ x, (1 + ‖(samplePart k x).1‖)^D ∂rawSample P n) ≤ C := by
  refine ⟨polyMgfBound p D (exp 2),by unfold polyMgfBound; positivity,?_⟩
  intro n np k _ P std mom
  exact moment_of_mgf D (fun x => (samplePart k x).1) (sample_meas n k).fst
    (sample_mgf np k P std mom q3 m0)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.sample_moment
