import ShortGaussDefs
/-! Smooth scalar kernels with mild growth in the Gaussian integration variable. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} {p : ℕ} {V : Set X}
abbrev Kernel (ι X : Type*) (p : ℕ) := ι → X → Vec p → ℝ

inductive Controlled (V : Set X) : Kernel ι X p → Prop
  | constant (f : ι → ℝ) (b : ∃ C : ℝ, ∀ i, |f i| ≤ C) :
      Controlled V (fun i _ _ => f i)
  | linear (a : X →L[ℝ] ℝ) (b : ∃ C : ℝ, ∀ t ∈ V, |a t| ≤ C) :
      Controlled V (fun _ t _ => a t)
  | spatial (j : Fin p) : Controlled V (fun _ _ y => y j)
  | add {f g} (hf : Controlled V f) (hg : Controlled V g) :
      Controlled V (fun i t y => f i t y + g i t y)
  | mul {f g} (hf : Controlled V f) (hg : Controlled V g) :
      Controlled V (fun i t y => f i t y * g i t y)
  | inv {f} (hf : Controlled V f) (pos : ∃ a : ℝ, 0 < a ∧ ∀ i, ∀ t ∈ V, ∀ y, a ≤ f i t y) :
      Controlled V (fun i t y => (f i t y)⁻¹)
  | sqrt {f} (hf : Controlled V f) (pos : ∃ a : ℝ, 0 < a ∧ ∀ i, ∀ t ∈ V, ∀ y, a ≤ f i t y) :
      Controlled V (fun i t y => √(f i t y))

namespace Controlled
variable {f g : Kernel ι X p}

theorem scalar (c : ℝ) : Controlled V (p:=p) (ι:=ι) (fun _ _ _ => c) :=
  constant _ ⟨|c|, fun _ => le_rfl⟩

theorem neg (h : Controlled V f) : Controlled V (fun i t y => -f i t y) := by
  simpa only [neg_one_mul] using (scalar (-1)).mul h

theorem sub (h : Controlled V f) (k : Controlled V g) :
    Controlled V (fun i t y => f i t y - g i t y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sq (h : Controlled V f) : Controlled V (fun i t y => (f i t y)^2) := by
  simpa only [pow_two] using h.mul h

theorem sum {α : Type*} (s : Finset α) (a : α → Kernel ι X p) (ha : ∀ j, Controlled V (a j)) :
    Controlled V (fun i t y => ∑ j ∈ s, a j i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (V:=V) (p:=p) (ι:=ι) 0)
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (ha j).add ih

theorem prod {α : Type*} (s : Finset α) (a : α → Kernel ι X p) (ha : ∀ j, Controlled V (a j)) :
    Controlled V (fun i t y => ∏ j ∈ s, a j i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (V:=V) (p:=p) (ι:=ι) 1)
  | @insert j s hj ih => simpa only [Finset.prod_insert hj] using (ha j).mul ih

theorem measurable (h : Controlled V f) (i : ι) (t : X) : Measurable (f i t) := by
  induction h with
  | constant => exact measurable_const
  | linear => exact measurable_const
  | spatial => exact measurable_pi_apply _
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv
  | sqrt _ _ ha => exact ha.sqrt


theorem diff (h : Controlled V f) :
    ∃ D : ι → X → Vec p → X →L[ℝ] ℝ,
      (∀ v, Controlled V (fun i t y => D i t y v)) ∧
      ∀ i, ∀ t ∈ V, ∀ y, HasFDerivAt (fun u => f i u y) (D i t y) t := by
  induction h with
  | constant a _ =>
    exact ⟨fun _ _ _ => 0, fun _ => scalar 0,fun i t _ _ => hasFDerivAt_const _ _⟩
  | linear a _ =>
    exact ⟨fun _ _ _ => a,fun v => scalar (a v),fun _ _ _ _ => a.hasFDerivAt⟩
  | spatial j =>
    exact ⟨fun _ _ _ => 0, fun _ => scalar 0,fun i t _ _ => hasFDerivAt_const _ _⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨b,hb,db⟩ := jh
    exact ⟨fun i t y => a i t y + b i t y,fun v => (ha v).add (hb v),
      fun i t ht y => (da i t ht y).add (db i t ht y)⟩
  | @mul f g hf hg ih jh =>
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨b,hb,db⟩ := jh
    exact ⟨fun i t y => f i t y • b i t y + g i t y • a i t y,
      fun v => (hf.mul (hb v)).add (hg.mul (ha v)),
      fun i t ht y => (da i t ht y).mul (db i t ht y)⟩
  | @inv f hf hp ih =>
    obtain ⟨a,ha,da⟩ := ih
    refine ⟨fun i t y => (-(f i t y ^ 2)⁻¹) • a i t y,?_,?_⟩
    · intro v
      simpa only [inv_pow] using ((hf.inv hp).sq.neg.mul (ha v))
    intro i t ht y
    obtain ⟨c,cp,lb⟩ := hp
    exact (hasDerivAt_inv (cp.trans_le (lb i t ht y)).ne').comp_hasFDerivAt t (da i t ht y)
  | @sqrt f hf hp ih =>
    obtain ⟨a,ha,da⟩ := ih
    have low : ∃ b : ℝ, 0 < b ∧ ∀ i, ∀ t ∈ V, ∀ y, b ≤ √(f i t y) := by
      obtain ⟨c,cp,lb⟩ := hp
      exact ⟨√c,sqrt_pos_of_pos cp,fun i t ht y => sqrt_le_sqrt (lb i t ht y)⟩
    refine ⟨fun i t y => (1/(2*√(f i t y))) • a i t y,?_,?_⟩
    · intro v
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul, one_div,mul_inv]
      exact ((scalar (2:ℝ)⁻¹).mul ((hf.sqrt hp).inv low)).mul (ha v)
    intro i t ht y
    obtain ⟨c,cp,lb⟩ := hp
    exact (da i t ht y).sqrt (cp.trans_le (lb i t ht y)).ne'

end Controlled
end SelfNormalized.FixedEndpoint.Short
