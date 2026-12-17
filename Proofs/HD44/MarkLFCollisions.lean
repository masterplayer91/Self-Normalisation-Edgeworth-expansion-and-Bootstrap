import HD44.MarkLFCauchy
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

variable [Fintype ι] {Q : Fin n → ProbabilityMeasure E}
  {F : Fin n → E → ℂ} {T : ι → Fin n → E → ℂ} {loss : Fin n → ℝ}

def attached (F : Fin n → E → ℂ) (T : ι → Fin n → E → ℂ)
    (σ : ι → Fin n) (i : Fin n) (y : E) :=
  F i y * ∏ j ∈ univ.filter (fun j => σ j = i),T j i y

theorem attached_bdd (fm : ∀ i,Bdd (F i)) (tm : ∀ j i,Bdd (T j i)) (σ : ι → Fin n) (i) :
    Bdd (attached F T σ i) :=
  (fm i).mul (Bdd.prod (h:=fun j => T j i) (fun j => tm j i) _)

omit [MeasurableSpace E] in
theorem attached_prod (F : Fin n → E → ℂ) (T : ι → Fin n → E → ℂ)
    (σ : ι → Fin n) (x : Fin n → E) :
    (∏ i,attached F T σ i (x i)) = (∏ i,F i (x i)) * ∏ j,T j (σ j) (x (σ j)) := by
  unfold attached
  rw [prod_mul_distrib,←prod_fiberwise univ σ (fun j => T j (σ j) (x (σ j)))]
  congr 1
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

theorem one_row_bound (Q : Fin n → ProbabilityMeasure E)
    (du : ∀ i,loss i ≤ 1)
    (dec : ∀ i, ‖∫ y,F i y ∂(Q i:Measure E)‖ ≤
      exp (-(loss i)) * ∫ y,‖F i y‖ ∂(Q i:Measure E))
    (σ : ι → Fin n) (i : Fin n) :
    ‖∫ y,attached F T σ i y ∂(Q i:Measure E)‖ ≤
      exp (((univ.filter (fun j => σ j = i)).card:ℝ) - loss i) *
        ∫ y,‖attached F T σ i y‖ ∂(Q i:Measure E) := by
  let S := univ.filter (fun j => σ j = i)
  by_cases h : S = ∅
  · unfold S at h
    simpa [attached,h] using dec i
  · have pos : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    refine (norm_integral_le_integral_norm _).trans ?_
    exact le_mul_of_one_le_left (integral_nonneg (fun _ => norm_nonneg _))
      (one_le_exp (sub_nonneg.mpr ((du i).trans pos)))

theorem assigned_bound (Q : Fin n → ProbabilityMeasure E)
    (du : ∀ i,loss i ≤ 1)
    (dec : ∀ i, ‖∫ y,F i y ∂(Q i:Measure E)‖ ≤
      exp (-(loss i)) * ∫ y,‖F i y‖ ∂(Q i:Measure E))
    (σ : ι → Fin n) :
    ‖∫ x,∏ i,attached F T σ i (x i) ∂indRows Q‖ ≤
    exp ((Fintype.card ι : ℝ) - ∑ i,loss i) *
      ∫ x,‖∏ i,attached F T σ i (x i)‖ ∂indRows Q := by
  let ms : ∀ _ : Fin n, MeasureSpace E := fun i => ⟨(Q i:Measure E)⟩
  have hc := @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => E)
    (attached F T σ) ms (fun i => inferInstanceAs (SigmaFinite (Q i:Measure E)))
  have hr := @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => E)
    (fun i x => ‖attached F T σ i x‖) ms (fun i => inferInstanceAs (SigmaFinite (Q i:Measure E)))
  change (∫ x,∏ i,attached F T σ i (x i) ∂indRows Q) =
    ∏ i,∫ y,attached F T σ i y ∂(Q i:Measure E) at hc
  change (∫ x,∏ i,‖attached F T σ i (x i)‖ ∂indRows Q) =
    ∏ i,∫ y,‖attached F T σ i y‖ ∂(Q i:Measure E) at hr
  simp_rw [hc,norm_prod,hr]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ =>
    one_row_bound Q du dec σ i)).trans_eq ?_
  rw [prod_mul_distrib,←Real.exp_sum,sum_sub_distrib]
  have c := sum_fiberwise univ σ (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at c
  rw [c]

end HD44.Six.MarkLF
