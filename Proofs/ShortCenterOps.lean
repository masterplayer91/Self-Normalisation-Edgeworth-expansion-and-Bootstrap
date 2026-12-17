import MixBoundDefs
import MixR28Proof
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

variable {D : ℝ} {F G : State p → ℝ}

theorem Reg.mono (hf : Reg k C F) (h : C ≤ D) : Reg k D F := hf.enlarge h

theorem Reg.add (hf : Reg k C F) (hg : Reg k D G) : Reg k (C+D) (fun x => F x + G x) := by
  have b (x : State p) : |F x + G x| ≤ C+D :=
    (abs_add_le ..).trans (add_le_add (hf.bound x) (hg.bound x))
  induction k generalizing C D F G with
  | zero => exact ⟨hf.meas.add hg.meas,b⟩
  | succ k ih =>
    refine ⟨b,hf.diff.add hg.diff,fun v => ?_⟩
    have eq : dir (fun x => F x + G x) v = fun x => dir F v x + dir G v x := by
      funext x
      unfold dir
      rw [((hf.diff x).hasFDerivAt.add (hg.diff x).hasFDerivAt).fderiv]
      rfl
    rw [eq,add_mul]
    exact ih (hf.next v) (hg.next v)
      (fun x => (abs_add_le ..).trans (add_le_add ((hf.next v).bound x) ((hg.next v).bound x)))

theorem Reg.sub (hf : Reg k C F) (hg : Reg k D G) : Reg k (C+D) (fun x => F x - G x) := by
  induction k generalizing C D F G with
  | zero => exact ⟨hf.meas.sub hg.meas,fun x => (abs_sub ..).trans (add_le_add (hf.bound x) (hg.bound x))⟩
  | succ k ih =>
    refine ⟨fun x => (abs_sub ..).trans (add_le_add (hf.bound x) (hg.bound x)),
      hf.diff.sub hg.diff,fun v => ?_⟩
    have eq : dir (fun x => F x - G x) v = fun x => dir F v x - dir G v x := by
      funext x
      unfold dir
      rw [((hf.diff x).hasFDerivAt.sub (hg.diff x).hasFDerivAt).fderiv]
      rfl
    rw [eq,add_mul]
    exact ih (hf.next v) (hg.next v)

theorem Reg.mul (hf : Reg k C F) (hg : Reg k D G) :
    Reg k ((2:ℝ)^k*C*D) (fun x => F x * G x) := by
  induction k generalizing C D F G with
  | zero =>
    refine ⟨hf.meas.mul hg.meas,fun x => ?_⟩
    rw [pow_zero,one_mul,abs_mul]
    exact mul_le_mul (hf.bound x) (hg.bound x) (abs_nonneg _) hf.nonneg
  | succ k ih =>
    refine ⟨?_,hf.diff.mul hg.diff,fun v => ?_⟩
    · intro x
      rw [abs_mul]
      apply (mul_le_mul (hf.bound x) (hg.bound x) (abs_nonneg _) hf.nonneg).trans
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hf.nonneg hg.nonneg) (one_le_pow₀ (by norm_num))
    have eq : dir (fun x => F x * G x) v =
        fun x => F x * dir G v x + G x * dir F v x := by
      funext x
      unfold dir
      rw [((hf.diff x).hasFDerivAt.mul (hg.diff x).hasFDerivAt).fderiv]
      rfl
    rw [eq]
    exact ((ih (hf.weaken (Nat.le_succ _)) (hg.next v)).add
      (ih (hg.weaken (Nat.le_succ _)) (hf.next v))).mono (by rw [pow_succ]; apply le_of_eq; ring)

theorem Reg.const_zero (p k : ℕ) : Reg k 0 (fun _ : State p => 0) := by
  induction k with
  | zero => exact ⟨measurable_const,by simp⟩
  | succ k ih =>
    refine ⟨by simp,differentiable_const _,fun v => ?_⟩
    have eq : dir (fun _ : State p => 0) v = fun _ => 0 := by funext x; simp [dir]
    rw [eq,zero_mul]; exact ih

theorem Reg.sum {m : ℕ} (f : Fin m → State p → ℝ) (hf : ∀ i, Reg k C (f i)) :
    Reg k ((m:ℝ)*C) (fun x => ∑ i, f i x) := by
  have aux (S : Finset (Fin m)) : Reg k ((S.card:ℝ)*C) (fun x => ∑ i ∈ S, f i x) := by
    induction S using Finset.induction_on with
    | empty => simpa using Reg.const_zero p k
    | @insert i S hi ih =>
      simp only [card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,sum_insert hi]
      exact ((hf i).add ih).mono (by apply le_of_eq; ring)
  simpa using aux univ

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.Reg.mul
