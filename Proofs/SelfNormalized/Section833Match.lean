import SelfNormalized.Section833Joint
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable [IsProbabilityMeasure μ] {Q C U L : α → ℝ}

/-- The population coefficient uses the SAME score as the moved statistic.
It includes the covariance of that score with the linear projection. -/
def population (Q C L H : α → ℝ) (d : ℝ) (x : α) :=
  Q x + d*(C x + L x * H x)

theorem Model.compensate (h : Model μ Q C U K) (g : Projection μ L M)
    (li : Integrable L μ) (lz : (∫ x, L x ∂μ) = 0) (τ d : ℝ) :
    let H := scoreFn μ τ d Q C U L
    Integrable (population Q C L H d) μ ∧
    |(∫ x, population Q C L H d x ∂μ) - (∫ x, lead d Q C L x ∂μ)| ≤
      factor τ*(K+M+M)*d^2 := by
  intro H
  let f := fun x => L x * (H x - Q x)
  obtain ⟨i,v⟩ := h.aug_covariance g τ d L g.meas li lz g.int g.bound
  have fi : Integrable f μ := i
  have k := (h.aug_bias g τ d).1
  have eq (x) : population Q C L H d x = lead d Q C L x + d*f x := by
    unfold f population lead
    ring
  refine ⟨?_,?_⟩
  · rw [funext eq]
    exact k.add (fi.const_mul d)
  simp_rw [eq]
  rw [integral_add k (fi.const_mul _),add_sub_cancel_left,integral_const_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left v (abs_nonneg d)).trans_eq ?_
  rw [←sq_abs d]
  ring

def charge (K M τ : ℝ) := (factor τ+|τ|)*(K+M)+factor τ*(K+M+M)

/-- Comparison on the original sample, at an arbitrary threshold frozen
before the data. The deterministic displacement uses the population
coefficient. Both charges are O(D²/n). -/
theorem Model.matching [NeZero n] (h : Model μ Q C U K) (g : Projection μ L M)
    (li : Integrable L μ) (lz : (∫ x, L x ∂μ) = 0) (τ : ℝ) (dn : 0 ≤ D) :
    let d := √(D/(n:ℝ))
    let H := scoreFn μ τ d Q C U L
    let m := ∫ v, population Q C L H d v ∂μ
    HasScore μ H ((factor τ)^2*(4*(K+M))) ∧
    Integrable (population Q C L H d) μ ∧
    ∃ b : ℝ, |b| ≤ charge K M τ*(D^2/n) ∧
      ∃ E : Set (Fin n → α), (Measure.pi (fun _ : Fin n => μ)).real E ≤ (K+M)*(D^2/n) ∧
        ∀ x ∉ E, D*empirical (raw τ d Q C L) x = D*(empirical H x+m)+b := by
  intro d H m
  let v := ∫ x, lead d Q C L x ∂μ
  obtain ⟨i,j⟩ := h.compensate g li lz τ d
  have e : |v-m| ≤ factor τ*(K+M+M)*d^2 := by rw [abs_sub_comm];exact j
  obtain ⟨b,bh,E,ep,a⟩ := h.raw_rate (n:=n) g τ dn
  refine ⟨h.aug_score g τ d,i,b + D*(v-m),?_,E,ep,?_⟩
  · refine (abs_add_le ..).trans ((add_le_add bh ?_).trans_eq
      (show (factor τ + |τ|)*(K+M)*(D^2/n) + factor τ*(K+M+M)*(D^2/n) =
        charge K M τ*(D^2/n) from by unfold charge;ring))
    rw [abs_mul,abs_of_nonneg dn]
    refine (mul_le_mul_of_nonneg_left e dn).trans_eq ?_
    have eq : d^2=D/n := sq_sqrt (by positivity)
    rw [eq]
    ring
  intro x hx
  rw [a x hx]
  change D*(empirical H x+v)+b = _
  ring

#print axioms Model.matching

end OrdinaryWildThreeHalves.Calibration
