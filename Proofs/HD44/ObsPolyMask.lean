import HD44.ObsPolyIndex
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

def labels : Tuple p → Fin 3 → Option (Slot p)
  | .inl u => ![some (u 0),none,none]
  | .inr (.inl u) => ![some (u 0),some (u 1),none]
  | .inr (.inr u) => ![some (u 0),some (u 1),some (u 2)]

def centered (P : RowLaw p) (x : Rows n p) (s : Slot p) :=
  Slot.increment P x s - delta P n s

def pick (s : Option (Slot p)) (b : Bool) := if b then s else none

def coef (P : RowLaw p) (n : ℕ) (s : Option (Slot p)) (b : Bool) :=
  if b then (1:ℝ) else match s with
    | none => 0
    | some l => -delta P n l

def atomProduct (P : RowLaw p) (n : ℕ) (g : Tuple p) (b : Mask) :=
  ∏ i, coef P n (labels g i) (b i)

def uProduct (P : RowLaw p) (x : Rows n p) (g : Tuple p) :=
  ∏ i, (labels g i).elim 1 (centered P x)

theorem pick_sum (P : RowLaw p) (x : Rows n p) (s : Option (Slot p)) :
    ∑ b : Bool,coef P n s b * entry P x (pick s b) = s.elim 1 (centered P x) := by
  cases s <;> simp [Fintype.sum_bool,coef,pick,entry,centered,sub_eq_add_neg]

theorem expansion (P : RowLaw p) (x : Rows n p) (g : Tuple p) :
    ∑ b : Mask,atomProduct P n g b * (∏ i,entry P x (pick (labels g i) (b i))) =
      uProduct P x g := by
  unfold uProduct
  simp_rw [←pick_sum P x]
  rw [Fintype.prod_sum (fun i b => coef P n (labels g i) b * entry P x (pick (labels g i) b))]
  simp only [prod_mul_distrib,atomProduct]

include mn mom
theorem coef_bound (rs : goalRate n p ≤ 1) (s : Option (Slot p)) (b : Bool) :
    |coef P n s b| ≤ 1+4*M := by
  have u : 0 ≤ 1+4*M := by positivity
  have h (z : Slot p) := (delta_bound mn mom rs z).trans
    (mul_le_of_le_one_left u (eps_le rs))
  cases b <;> cases s <;> simp [coef]
  all_goals first | exact h _ | linarith

theorem mask_bound (rs : goalRate n p ≤ 1) (g : Tuple p) (b : Mask) :
    |atomProduct P n g b| ≤ (1+4*M)^3 := by
  rw [atomProduct,Finset.abs_prod]
  have h := prod_le_prod (s:=univ) (fun i _ => abs_nonneg _)
    (fun i _ => coef_bound mn mom rs (labels g i) (b i))
  simpa using h

end Observed
end Cubic
end Osc
end HD44.Six
