import SelfNormalized.Section833Augment
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable [IsProbabilityMeasure μ] {Q C U L : α → ℝ}

theorem Model.aug_covariance (h : Model μ Q C U K) (g : Projection μ L M)
    (τ d : ℝ) (X : α → ℝ) (xm : Measurable X)
    (xi : Integrable X μ) (xz : (∫ x, X x ∂μ) = 0)
    (x4 : Integrable (fun x => X x ^ 4) μ) (xb : (∫ x, X x ^ 4 ∂μ) ≤ M) :
    let H := scoreFn μ τ d Q C U L
    Integrable (fun x => X x * (H x - Q x)) μ ∧
    |∫ x, X x * (H x - Q x) ∂μ| ≤ factor τ * (|d| * (K+M+M)) := by
  intro H
  let f := fun x => X x * (center μ (mark τ d Q C U L) x - normalizedQ τ Q x)
  have tp := factor_pos τ
  obtain ⟨i,est⟩ := (h.augment g τ d).covariance d X xm xi xz x4 xb
  have eq (x) : X x * (H x - Q x) = factor τ * f x := by
    change X x * (factor τ * center μ (mark τ d Q C U L) x - Q x) =
      factor τ * (X x * (center μ (mark τ d Q C U L) x - Q x / factor τ))
    rw [mul_left_comm (factor τ),mul_sub (factor τ), mul_div_cancel₀ _ tp.ne']
  simp_rw [eq]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,abs_mul,abs_of_pos tp]
  exact mul_le_mul_of_nonneg_left est tp.le

/-- Exact additive row decomposition. No independence from the sample
statistic is required. The shift is deterministic and the exception
depends only on the common fourth-power envelope. -/
theorem Model.identity [NeZero n] (h : Model μ Q C U K) (g : Projection μ L M)
    (τ d : ℝ) :
    ∃ β : ℝ, |β| ≤ (factor τ + |τ|)*d^2*(K+M) ∧
    ∀ x : Fin n → α, x ∉ bad n d (expandedU U L) →
    empirical (raw τ d Q C L) x =
      empirical (scoreFn μ τ d Q C U L) x + (∫ v, lead d Q C L v ∂μ) + β := by
  let z := ∫ v, lead d Q C L v ∂μ
  let f := mark τ d Q C U L
  let u := factor τ*(∫ v, f v ∂μ)
  refine ⟨u-z,?_,?_⟩
  · rw [abs_sub_comm]; exact (h.aug_bias g τ d).2
  intro x hx
  have eq (i) : raw τ d Q C L (x i) = scoreFn μ τ d Q C U L (x i)+u := by
    have cap : d^4*(U (x i)+L (x i)^4) ≤ 1 := le_of_not_gt (fun k => hx ⟨i,k⟩)
    change poly τ d (Q (x i)) (C (x i)) (L (x i)) =
      factor τ*(f (x i) - ∫ v, f v ∂μ) + factor τ*(∫ v, f v ∂μ)
    rw [mul_sub,sub_add_cancel]
    exact ((h.dom (x i)).exact_row τ d (L (x i)) cap).symm
  unfold empirical
  simp_rw [eq]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)]
  unfold z
  ring

/-- The representation holds simultaneously over samples off one outer exceptional event. -/
theorem Model.raw_rate [NeZero n] (h : Model μ Q C U K) (g : Projection μ L M)
    (τ : ℝ) (dn : 0 ≤ D) :
    let d := √(D/(n:ℝ))
    let H := scoreFn μ τ d Q C U L
    let m := ∫ v, lead d Q C L v ∂μ
    ∃ b : ℝ, |b| ≤ (factor τ + |τ|)*(K+M)*(D^2/n) ∧
      ∃ E : Set (Fin n → α), (Measure.pi (fun _ : Fin n => μ)).real E ≤ (K+M)*(D^2/n) ∧
        ∀ x ∉ E, D*empirical (raw τ d Q C L) x = D*(empirical H x+m)+b := by
  intro d H m
  obtain ⟨β,b,e⟩ := h.identity (n:=n) g τ d
  obtain ⟨m₁,m₂⟩ := scaled (n:=n) (K:=K+M) dn
  refine ⟨D*β,?_,bad n d (expandedU U L),
    ((h.augment g τ d).bad_sample n d).trans_eq m₂,?_⟩
  · rw [abs_mul,abs_of_nonneg dn]
    refine (mul_le_mul_of_nonneg_left b dn).trans_eq ?_
    change D*((factor τ+|τ|)*d^2*(K+M)) = _
    rw [mul_assoc (factor τ+|τ|) (K+M),←m₁]
    unfold d
    ring
  intro x hx
  rw [e x hx,mul_add]

#print axioms Model.raw_rate
#print axioms Model.aug_covariance

end OrdinaryWildThreeHalves.Calibration
