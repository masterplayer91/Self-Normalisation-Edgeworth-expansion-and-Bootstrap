import HD44.MixedFaces
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p}
theorem insert_label (j : Fin p) (h : deg e < 4) :
    ∃ f : Index p, deg f = deg e + 1 ∧ ∀ x, mono f x = x j * mono e x := by
  have kj : (e j : ℕ) < 4 :=
    lt_of_le_of_lt (single_le_sum (f:=fun k => (e k : ℕ)) (by intros;omega) (mem_univ _)) h
  let f : Index p := fun k => if k = j then ⟨(e j:ℕ)+1,by omega⟩ else e k
  have z (k : Fin p) : (f k:ℕ) = (e k:ℕ) + if k=j then 1 else 0 := by
    by_cases u : k=j <;> simp [f,u]
  refine ⟨f,?_,?_⟩
  · simp only [deg,z,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  intro x
  have v (k : Fin p) : x k^(f k:ℕ) = (if k=j then x j else 1) * x k^(e k:ℕ) := by
    rw [z];by_cases u : k=j <;> simp [u,pow_succ,mul_comm]
  simp only [mono,v,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,if_true]

theorem two_label (j k : Fin p) :
    ∃ e : Index p,deg e = 2 ∧ ∀ x,mono e x = x j*x k := by
  obtain ⟨f,h,a⟩ := insert_label j (e:=single k) (by rw [degree_single];decide)
  exact ⟨f,by rw [h,degree_single],fun x => by rw [a,single_value]⟩
theorem three_label (j k l : Fin p) :
    ∃ e : Index p,deg e = 3 ∧ ∀ x,mono e x = x j*(x k*x l) := by
  obtain ⟨e,u,v⟩ := two_label k l
  obtain ⟨f,h,a⟩ := insert_label j (e:=e) (by rw [u];decide)
  exact ⟨f,by rw [h,u],fun x => by rw [a,v]⟩
theorem four_label (j k l m : Fin p) :
    ∃ e : Index p,deg e = 4 ∧ ∀ x,mono e x = x j*(x k*x l*x m) := by
  obtain ⟨e,u,v⟩ := three_label k l m
  obtain ⟨f,h,a⟩ := insert_label j (e:=e) (by rw [u];decide)
  exact ⟨f,by rw [h,u],fun x => by rw [a,v];ring⟩

def picked (n : ℕ) (e : Index p) (c : ℝ) : Input p :=
  ⟨c,fun r => (if r=e then 1 else 0) * mu n p ^deg r⟩

theorem membership (l : 2 ≤ deg e) (u : deg e ≤ 4) : e ∈ liftIndices p 4 :=
  mem_filter.mpr ⟨mem_univ _,le_trans (by decide : 1 ≤ 2) l,u⟩

theorem picked_axis (l : 2 ≤ deg e) (u : deg e ≤ 4) (ap : 1 ≤ A) (c : ℝ) :
    Nonempty (Axis n (picked n e c).a A) := by
  refine ⟨⟨fun r => if r=e then 1 else 0,ap,?_,?_,fun _ => rfl⟩⟩
  · simpa [apply_ite abs,Finset.sum_ite_eq',membership l u] using ap
  intro r hr
  simp [show r ≠ e from fun q => by subst r;omega]

theorem picked_row (l : 2 ≤ deg e) (u : deg e ≤ 4) (c : ℝ) (x : Vec p) :
    poly (picked n e c).a (clip n x) = atom n e x := by
  simp [picked,poly,ite_mul,Finset.sum_ite_eq',membership l u,atom]

theorem picked_eval (l : 2 ≤ deg e) (u : deg e ≤ 4) (c : ℝ) (x : Rows n p) :
    (picked n e c).eval x = c + ∑ i, atom n e (x i) := by
  simp only [Input.eval,picked_row l u];rfl

end Cubic
end Osc
end HD44.Six
