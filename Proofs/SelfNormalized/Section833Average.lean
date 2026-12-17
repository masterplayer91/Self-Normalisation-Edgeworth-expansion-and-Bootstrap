import SelfNormalized.Section833Tilt
import SelfNormalized.Section833Shift
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {P : ProbabilityMeasure α} {f g : α → ℝ} {A : ℝ}

theorem iid_average [NeZero n] (fm : Measurable f) (fi : Integrable f (P : Measure α)) :
    Integrable (empirical (n:=n) f) (sample P n) ∧
    (∫ x, empirical f x ∂sample P n) = ∫ y, f y ∂(P:Measure α) := by
  have r (i : Fin n) := sample_row_preserving P i
  have i (j : Fin n) : Integrable (fun x => f (x j)) (sample P n) :=
    ((r j).integrable_comp fm.aestronglyMeasurable).mpr fi
  have e (j : Fin n) : (∫ x, f (x j) ∂sample P n) = ∫ y, f y ∂(P:Measure α) := by
    have q := integral_map (μ:=sample P n) (r j).measurable.aemeasurable
      (show AEStronglyMeasurable f _ from fm.aestronglyMeasurable)
    rw [(r j).map_eq] at q
    exact q.symm
  refine ⟨(integrable_finset_sum _ (fun j _ => i j)).div_const _,?_⟩
  unfold empirical
  rw [integral_div,integral_finset_sum _ (fun j _ => i j)]
  simp_rw [e]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]

theorem tilted_average [NeZero n] (gm : Measurable g) (cap : ∀ x, |g x| ≤ A)
    (fm : Measurable f) (fi : Integrable f (P : Measure α)) (fn : ∀ x, 0 ≤ f x)
    (e : (∫ x, f x ∂(P:Measure α)) ≤ K) :
    let Q := rowTilt P g gm cap
    Integrable (empirical (n:=n) f) (sample Q n) ∧
      (∫ x, empirical f x ∂sample Q n) ≤ exp (2*A)*K := by
  intro Q
  have i : Integrable f (Q:Measure α) := integrable_row_tilt P gm cap fi
  obtain ⟨j,v⟩ := iid_average (P:=Q) (n:=n) fm i
  exact ⟨j,v.le.trans ((tilted_expectation_bound P gm cap fi fn).trans
    (mul_le_mul_of_nonneg_left e (exp_nonneg _)))⟩

def secondPrice (n : ℕ) (K A a : ℝ) :=
  2*(exp (2*A)*K/(n:ℝ)) + 2*(exp (2*A)*|a| * ((K+1)/2))^2

theorem price_nn (n : ℕ) (kn : 0 ≤ K) (A a : ℝ) : 0 ≤ secondPrice n K A a := by
  unfold secondPrice; positivity

/-- The L² hypotheses above are enough for the block strip even
under an exponential tilt in a different coordinate. -/
theorem tilted_feature [NeZero n] (s : HasScore (P : Measure α) f K)
    {a : ℝ} (vm : Measurable g) (v₂ : Integrable (fun x => g x^2) (P : Measure α))
    (vb : (∫ x, g x^2 ∂(P : Measure α)) ≤ 1)
    (cap : ∀ x, |a*g x| ≤ A) :
    let Q := rowTilt P (fun x => a*g x) (measurable_const.mul vm) cap
    Integrable (fun x => empirical f x ^ 2) (sample Q n) ∧
      (∫ x, empirical f x ^ 2 ∂sample Q n) ≤ secondPrice n K A a :=
  tilted_second s vm v₂ vb cap

#print axioms tilted_average

end OrdinaryWildThreeHalves.Calibration
