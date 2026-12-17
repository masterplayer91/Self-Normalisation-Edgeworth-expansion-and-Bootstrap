import BlockSymmetric
/-! The linear corrections are evaluated on the original rows. The other
rows may enter their coefficients. This distinction avoids any false claim
that clipping preserves a zero mean. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

abbrev Correction (p r : ℕ) := Fin (r+1) → Fin p → Rows r p → ℝ

def adjust (a : Correction p r) (x : Rows (r+1) p) : ℝ :=
  ∑ i, ∑ l, x i l * a i l (fun j => x (i.succAbove j))

theorem linear_cancel (P : RowLaw p) (std : standardRows P) (mom : momentBound P q M)
    (q1 : 1 ≤ q) (i : Fin (r+1)) (l : Fin p) (a : Rows r p → ℝ)
    (ia : Integrable a (rawSample P r)) :
    let f := fun x : Rows (r+1) p => x i l * a (fun j => x (i.succAbove j))
    Integrable f (rawSample P (r+1)) ∧ (∫ x, f x ∂rawSample P (r+1)) = 0 := by
  intro f
  let μ := (P : Measure (Vec p))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => Vec p) i
  have mp : MeasurePreserving e (rawSample P (r+1)) (μ.prod (rawSample P r)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) => μ) i
  let L := fun x : Vec p => x l
  have li : Integrable L μ := by
    apply Curve.coeff_integrable (r:=1) (zero_le_one : (0:ℝ) ≤ 1) P mom
      (by simpa using q1) L (measurable_pi_apply l)
    intro x
    rw [one_mul,pow_one]
    exact (norm_le_pi_norm x l).trans (le_max_right ..)
  let F := fun z : Vec p × Rows r p => L z.1 * a z.2
  have fi : Integrable F (μ.prod (rawSample P r)) := li.mul_prod ia
  have e0 : (∫ x, L x ∂μ) = 0 := (std l).1
  refine ⟨(mp.integrable_comp fi.aestronglyMeasurable).mpr fi,?_⟩
  change (∫ x, F (e x) ∂rawSample P (r+1)) = 0
  rw [mp.integral_comp e.measurableEmbedding F]
  exact (integral_prod_mul L a).trans (by rw [e0,zero_mul])

theorem adjust_cancel (P : RowLaw p) (std : standardRows P) (mom : momentBound P q M)
    (q1 : 1 ≤ q) (a : Correction p r) (ia : ∀ i l, Integrable (a i l) (rawSample P r)) :
    Integrable (adjust a) (rawSample P (r+1)) ∧ (∫ x, adjust a x ∂rawSample P (r+1)) = 0 := by
  have h (i : Fin (r+1)) (l : Fin p) := linear_cancel P std mom q1 i l (a i l) (ia i l)
  have k (i : Fin (r+1)) := integrable_finset_sum univ (fun l _ => (h i l).1)
  constructor
  · exact integrable_finset_sum _ (fun i _ => k i)
  unfold adjust
  rw [integral_finset_sum _ (fun i _ => k i)]
  apply sum_eq_zero; intro i _
  rw [integral_finset_sum _ (fun l _ => (h i l).1)]
  exact sum_eq_zero fun l _ => (h i l).2

theorem adjusted_eval (P : RowLaw p) (std : standardRows P) (mom : momentBound P q M)
    (q1 : 1 ≤ q) (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)} (mb : MeasurableSet B)
    (hr : r+1 < n) (a : Correction p r) (ia : ∀ i l, Integrable (a i l) (rawSample P r)) :
    (∫ x, alternating A B n x - adjust a x ∂rawSample P (r+1)) =
      (n.choose (r+1):ℝ) * fd (actual P A B n) (r+1) 0 := by
  obtain ⟨hi,hz⟩ := adjust_cancel P std mom q1 a ia
  rw [integral_sub (alternating_integrable P A mb _ _) hi,hz,sub_zero]
  exact alternating_eval P A mb hr

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.adjusted_eval
