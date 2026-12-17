import HD44.SlotBias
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

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

theorem centered_weaken {g : Input p} (h : g.Centered P n A) (ab : A ≤ B) :
    g.Centered P n B := by
  obtain ⟨⟨ax⟩,t⟩ := h
  exact ⟨⟨⟨ax.w,ax.one.trans ab,ax.l1.trans ab,ax.low,ax.eq⟩⟩,t.trans ab⟩

def entry (P : RowLaw p) (x : Rows n p) : Option (Slot p) → ℝ
  | none => 1
  | some s => Slot.increment P x s

include mn mom
theorem empirical_input (rs : goalRate n p ≤ 1) (a : Option (Slot p)) :
    ∃ g : Input p, g.Centered P n (1+4*M) ∧ ∀ x : Rows n p,g.eval x = entry P x a := by
  cases a with
  | none =>
    let g : Input p := ⟨1,fun _ => 0⟩
    refine ⟨g,⟨⟨⟨fun _ => 0,by linarith,?_,fun _ _ => rfl,?_⟩⟩,?_⟩,?_⟩
    · simp;linarith
    · simp [g]
    · simp [g,poly];linarith
    · intro x; simp [g,Input.eval,poly,entry]
  | some a =>
    cases a with
    | cov j k =>
      obtain ⟨e,h,f⟩ := two_label j k
      refine ⟨_,cov_center mn mom rs h j k f,?_⟩
      intro x
      rw [picked_eval h.ge (by omega)]
      simp only [entry,Slot.increment,v2,gram,atom,h,f,clip,trim,←mul_sum]
      ring
    | third j k l =>
      obtain ⟨e,h,f⟩ := three_label j k l
      refine ⟨_,high_center mn mom rs h.ge (by omega),?_⟩
      intro x
      rw [picked_eval (by omega) (by omega),zero_add]
      apply sum_congr rfl
      intro i _
      simp only [atom,h,f,Correction.z,clip,trim]
      ring
    | fourth j k l m =>
      obtain ⟨e,h,f⟩ := four_label j k l m
      refine ⟨_,high_center mn mom rs (e:=e) (by omega) h.le,?_⟩
      intro x
      rw [picked_eval (by omega) (by omega),zero_add]
      apply sum_congr rfl
      intro i _
      simp only [atom,h,f,Correction.z,clip,trim]
      ring

end Cubic
end Osc
end HD44.Six
