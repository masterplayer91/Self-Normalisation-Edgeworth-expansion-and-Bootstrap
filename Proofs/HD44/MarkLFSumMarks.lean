import HD44.MarkLFCollisions
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

variable [Fintype ι] {F : Fin n → E → ℂ} {T : ι → Fin n → E → ℂ} {loss : Fin n → ℝ}

def totals (T : ι → Fin n → E → ℂ) (x : Fin n → E) :=
  ∏ j,∑ i,T j i (x i)
def majorant (T : ι → Fin n → E → ℂ) (x : Fin n → E) :=
  ∏ j,∑ i,‖T j i (x i)‖

theorem totals_bdd (tm : ∀ j i,Bdd (T j i)) : Bdd (totals T) :=
  Bdd.prod (h:=fun j (x : Fin n → E) => ∑ i,T j i (x i))
    (fun j => Bdd.sum (h:=fun i (x : Fin n → E) => T j i (x i))
      (fun i => (tm j i).comp (measurable_pi_apply i)) _) _

omit [MeasurableSpace E] in
theorem expand (F : Fin n → E → ℂ) (T : ι → Fin n → E → ℂ) (x : Fin n → E) :
    (∏ i,F i (x i))*totals T x = ∑ σ : ι → Fin n, ∏ i,attached F T σ i (x i) := by
  simp_rw [totals,attached_prod,Fintype.prod_sum (fun j i => T j i (x i)),mul_sum]

omit [MeasurableSpace E] in
theorem expand_norm (F : Fin n → E → ℂ) (T : ι → Fin n → E → ℂ) (x : Fin n → E) :
    ‖∏ i,F i (x i)‖ * majorant T x = ∑ σ : ι → Fin n,‖∏ i,attached F T σ i (x i)‖ := by
  simp_rw [majorant,attached_prod,Fintype.prod_sum (fun j i => ‖T j i (x i)‖),mul_sum,norm_mul,norm_prod]

/-- Exact recombination of the nonnegative expansion. The probability measures
may vary with each row and with every point of the extraction polydisc. -/
theorem marked_tail (Q : Fin n → ProbabilityMeasure E)
    (fm : ∀ i,Bdd (F i)) (tm : ∀ j i,Bdd (T j i)) (du : ∀ i,loss i ≤ 1)
    (dec : ∀ i, ‖∫ y,F i y ∂(Q i:Measure E)‖ ≤
      exp (-(loss i)) * ∫ y,‖F i y‖ ∂(Q i:Measure E)) :
    ‖∫ x,(∏ i,F i (x i))*totals T x ∂indRows Q‖ ≤
    exp ((Fintype.card ι : ℝ) - ∑ i,loss i) *
      ∫ x,‖∏ i,F i (x i)‖ * majorant T x ∂indRows Q := by
  have hi (σ : ι → Fin n) :
      Integrable (fun x => ∏ i,attached F T σ i (x i)) (indRows Q) :=
    (Bdd.prod (h:=fun i (x : Fin n → E) => attached F T σ i (x i))
      (fun i => (attached_bdd fm tm σ i).comp (measurable_pi_apply i)) _).int _
  simp_rw [expand,expand_norm]
  rw [integral_finset_sum _ (fun σ _ => hi σ),integral_finset_sum _ (fun σ _ => (hi σ).norm),mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun σ _ => assigned_bound Q du dec σ)

theorem fitted_tail {u : Fin n → ℝ} (Q : Fin n → ProbabilityMeasure E)
    (fm : ∀ i,Bdd (F i)) (tm : ∀ j i,Bdd (T j i)) (du : ∀ i,loss i ≤ 1)
    (dec : ∀ i, ‖∫ y,F i y ∂(Q i:Measure E)‖ ≤
      exp (-(loss i)) * ∫ y,‖F i y‖ ∂(Q i:Measure E))
    (cap : ∀ j (x : Fin n → E), ∑ i,‖T j i (x i)‖ ≤ A) (an : 0 ≤ A)
    (zn : ∀ i,(∫ y,‖F i y‖ ∂(Q i:Measure E)) ≤ exp (u i)) :
    ‖∫ x,(∏ i,F i (x i))*totals T x ∂indRows Q‖ ≤
    exp ((Fintype.card ι : ℝ) - (∑ i,loss i) + ∑ i,u i) * A^(Fintype.card ι) := by
  have hi (σ : ι → Fin n) :
      Integrable (fun x => ‖∏ i,attached F T σ i (x i)‖) (indRows Q) :=
    ((Bdd.prod (h:=fun i (x : Fin n → E) => attached F T σ i (x i))
      (fun i => (attached_bdd fm tm σ i).comp (measurable_pi_apply i)) _).int _).norm
  have h : Integrable (fun x => ‖∏ i,F i (x i)‖ * majorant T x) (indRows Q) := by
    simp_rw [expand_norm]
    exact integrable_finset_sum _ (fun σ _ => hi σ)
  have f : Integrable (fun x => ‖∏ i,F i (x i)‖) (indRows Q) :=
    ((Bdd.prod (h:=fun i (x : Fin n → E) => F i (x i)) (fun i => (fm i).comp (measurable_pi_apply i)) _).int _).norm
  have id : (∫ x,‖∏ i,F i (x i)‖ ∂indRows Q) = ∏ i,∫ y,‖F i y‖ ∂(Q i:Measure E) := by
    simp_rw [norm_prod]
    let ms : ∀ _ : Fin n, MeasureSpace E := fun i => ⟨(Q i:Measure E)⟩
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => E)
      (fun i x => ‖F i x‖) ms (fun i => inferInstanceAs (SigmaFinite (Q i:Measure E)))
  refine (marked_tail Q fm tm du dec).trans ?_
  rw [exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h' (x : Fin n → E) : majorant T x ≤ A^Fintype.card ι :=
    (prod_le_prod (s:=univ) (fun _ _ => by positivity) (fun j _ => cap j x)).trans_eq (by simp)
  refine (integral_mono h (f.mul_const (A^Fintype.card ι))
    (fun x => mul_le_mul_of_nonneg_left (h' x) (norm_nonneg _))).trans ?_
  rw [integral_mul_const,id,exp_sum]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i _ => zn i)) (by positivity)

end HD44.Six.MarkLF
