import Corollary26Polynomial

/-! Polynomial Gaussian integrands on a one-parameter family of open intervals.
One differentiation costs the weight w i. The class keeps this weight out
of the polynomial that is differentiated at the next step. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology
variable {ι : Type*} {p : ℕ} {U : ι → Set ℝ} {w : ι → ℝ}

abbrev Kernel (ι : Type*) (p : ℕ) := ι → ℝ → Vec p → ℝ

inductive Controlled (U : ι → Set ℝ) (w : ι → ℝ) : Kernel ι p → Prop
  | constant (f : ι → ℝ) (b : ∃ C : ℝ, ∀ i, |f i| ≤ C) :
      Controlled U w (fun i _ _ => f i)
  | linear (a : ι → ℝ) (bd : ∃ C : ℝ, ∀ i, |a i / w i| ≤ C)
      (b : ∃ C : ℝ, ∀ i, ∀ t ∈ U i, |t * a i| ≤ C) :
      Controlled U w (fun i t _ => t * a i)
  | spatial (j : Fin p) : Controlled U w (fun _ _ y => y j)
  | add {f g} (hf : Controlled U w f) (hg : Controlled U w g) :
      Controlled U w (fun i t y => f i t y + g i t y)
  | mul {f g} (hf : Controlled U w f) (hg : Controlled U w g) :
      Controlled U w (fun i t y => f i t y * g i t y)
  | inv {f} (hf : Controlled U w f) (pos : ∃ a : ℝ, 0 < a ∧ ∀ i, ∀ t ∈ U i, ∀ y, a ≤ f i t y) :
      Controlled U w (fun i t y => (f i t y)⁻¹)
  | sqrt {f} (hf : Controlled U w f) (pos : ∃ a : ℝ, 0 < a ∧ ∀ i, ∀ t ∈ U i, ∀ y, a ≤ f i t y) :
      Controlled U w (fun i t y => √(f i t y))

namespace Controlled
variable {f g : Kernel ι p}

theorem scalar (c : ℝ) : Controlled U w (p:=p) (fun _ _ _ => c) :=
  constant _ ⟨|c|, fun _ => le_rfl⟩

theorem neg (h : Controlled U w f) : Controlled U w (fun i t y => -f i t y) := by
  simpa only [neg_one_mul] using (scalar (-1)).mul h

theorem sub (h : Controlled U w f) (k : Controlled U w g) :
    Controlled U w (fun i t y => f i t y - g i t y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sq (h : Controlled U w f) : Controlled U w (fun i t y => (f i t y)^2) := by
  simpa only [pow_two] using h.mul h

theorem sum {α : Type*} (s : Finset α) (a : α → Kernel ι p) (ha : ∀ j, Controlled U w (a j)) :
    Controlled U w (fun i t y => ∑ j ∈ s, a j i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (U:=U) (w:=w) (p:=p) 0)
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (ha j).add ih

theorem prod {α : Type*} (s : Finset α) (a : α → Kernel ι p) (ha : ∀ j, Controlled U w (a j)) :
    Controlled U w (fun i t y => ∏ j ∈ s, a j i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (U:=U) (w:=w) (p:=p) 1)
  | @insert j s hj ih => simpa only [Finset.prod_insert hj] using (ha j).mul ih

theorem measurable (h : Controlled U w f) (i : ι) (t : ℝ) : Measurable (f i t) := by
  induction h with
  | constant => exact measurable_const
  | linear => exact measurable_const
  | spatial => exact measurable_pi_apply _
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv
  | sqrt _ _ ha => exact ha.sqrt

theorem diff (h : Controlled U w f) (wp : ∀ i, 0 < w i) :
    ∃ g, Controlled U w g ∧ ∀ i, ∀ t ∈ U i, ∀ y,
      HasDerivAt (fun u => f i u y) (w i * g i t y) t := by
  induction h with
  | constant a _ =>
    refine ⟨_,scalar 0,?_⟩
    intro i t _ y
    simpa using hasDerivAt_const t (a i)
  | linear a bd _ =>
    refine ⟨_,constant (fun i => a i / w i) bd,?_⟩
    intro i t _ y
    rw [mul_div_cancel₀ _ (wp i).ne']
    simpa using (hasDerivAt_id' t).mul_const (a i)
  | spatial j =>
    refine ⟨_,scalar 0,?_⟩
    intro i t _ y
    simpa using hasDerivAt_const t (y j)
  | add _ _ ih jh =>
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨b,hb,db⟩ := jh
    refine ⟨_,ha.add hb,?_⟩
    intro i t ht y
    rw [mul_add]
    exact (da i t ht y).add (db i t ht y)
  | mul hf hg ih jh =>
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨b,hb,db⟩ := jh
    refine ⟨_,(ha.mul hg).add (hf.mul hb),?_⟩
    intro i t ht y
    convert (da i t ht y).mul (db i t ht y) using 1
    ring
  | inv hf hp ih =>
    obtain ⟨a,ha,da⟩ := ih
    refine ⟨_,(ha.mul (hf.inv hp).sq).neg,?_⟩
    intro i t ht y
    obtain ⟨c,cp,lb⟩ := hp
    convert (da i t ht y).inv (cp.trans_le (lb i t ht y)).ne' using 1
    rw [div_eq_mul_inv, inv_pow]; ring
  | @sqrt f hf hp ih =>
    obtain ⟨a,ha,da⟩ := ih
    have low : ∃ b : ℝ, 0 < b ∧ ∀ i, ∀ t ∈ U i, ∀ y, b ≤ √(f i t y) := by
      obtain ⟨c,cp,lb⟩ := hp
      exact ⟨√c,sqrt_pos_of_pos cp,fun i t ht y => sqrt_le_sqrt (lb i t ht y)⟩
    refine ⟨_,((scalar (1/2)).mul ha).mul ((hf.sqrt hp).inv low),?_⟩
    intro i t ht y
    obtain ⟨c,cp,lb⟩ := hp
    convert (da i t ht y).sqrt (cp.trans_le (lb i t ht y)).ne' using 1
    simp only [div_eq_mul_inv, mul_inv]; ring

end Controlled
end SelfNormalized.FixedEndpoint.Curve
