import HD44.ObsPolyShift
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

set_option linter.unusedSectionVars false
namespace Observed

abbrev SlotCode (p : ℕ) :=
  Fin p × Fin p ⊕ Fin p × Fin p × Fin p ⊕ Fin p × Fin p × Fin p × Fin p

def encode : Slot p ≃ SlotCode p where
  toFun
    | .cov j k => .inl (j,k)
    | .third j k l => .inr (.inl (j,k,l))
    | .fourth j k l m => .inr (.inr (j,k,l,m))
  invFun
    | .inl (j,k) => .cov j k
    | .inr (.inl (j,k,l)) => .third j k l
    | .inr (.inr (j,k,l,m)) => .fourth j k l m
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (⟨j,k⟩|⟨j,k,l⟩|⟨j,k,l,m⟩) <;> rfl

scoped instance slotFintype (p : ℕ) : Fintype (Slot p) := Fintype.ofEquiv _ encode.symm

abbrev Tuple (p : ℕ) := (Fin 1 → Slot p) ⊕ (Fin 2 → Slot p) ⊕ (Fin 3 → Slot p)
abbrev Mask := Fin 3 → Bool
abbrev Terms (p : ℕ) := Tuple p × Mask

theorem card_slot : Fintype.card (Slot p) = p^2+p^3+p^4 := by
  rw [Fintype.card_congr encode]
  simp only [SlotCode,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem card_terms :
    Fintype.card (Terms p) ≤ 648*p^12 := by
  have up : 1 ≤ p := NeZero.pos p
  have h : Fintype.card (Slot p) ≤ 3*p^4 := by
    rw [card_slot]
    have a := Nat.pow_le_pow_right up (show 2 ≤ 4 by decide)
    have b := Nat.pow_le_pow_right up (show 3 ≤ 4 by decide)
    omega
  have low : 1 ≤ Fintype.card (Slot p) := by
    rw [card_slot]
    have q : 1 ≤ p^2 := one_le_pow₀ up
    omega
  have a := Nat.pow_le_pow_right low (show 1 ≤ 3 by decide)
  have b := Nat.pow_le_pow_right low (show 2 ≤ 3 by decide)
  have c := Nat.pow_le_pow_left h 3
  rw [mul_pow,← pow_mul] at c
  simp only [Terms,Tuple,Mask,Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  norm_num at c a ⊢
  omega

theorem number (h : 660 ≤ A) :
    (Fintype.card (Terms p):ℝ) ≤ exp (A*Dsize n p) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have m : (648:ℝ) ≤ exp 648 := by linarith [Real.add_one_le_exp 648]
  have u : (Fintype.card (Terms p):ℝ) ≤ 648*(p:ℝ)^12 := by exact_mod_cast card_terms
  refine u.trans ((mul_le_mul_of_nonneg_right m (by positivity)).trans ?_)
  have d := size_lb (n:=n) (p:=p)
  have lp : log p ≤ Dsize n p := by unfold Dsize;linarith [log_natCast_nonneg n]
  rw [show (p:ℝ)^12 = exp ((12:ℕ)*log p) by rw [exp_nat_mul,exp_log pp],←exp_add,exp_le_exp]
  norm_num
  linarith only [lp,d,mul_le_mul_of_nonneg_right h (zero_le_one.trans d)]

end Observed
end Cubic
end Osc
end HD44.Six
