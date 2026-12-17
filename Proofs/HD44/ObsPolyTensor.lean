import HD44.ObsPolyMask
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

/-- Expand at the deterministic clipped center and then express it in
the existing unshifted slot basis. Each slot triple has eight masks. -/
def tensor (P : RowLaw p) (n : ℕ) (base : ℝ) (w : Tuple p → ℝ) : Tensor p where
  count := Fintype.card (Terms p)
  constant := base
  w i := let a := (Fintype.equivFin (Terms p)).symm i
         w a.1 * atomProduct P n a.1 a.2
  label i r := let a := (Fintype.equivFin (Terms p)).symm i
               pick (labels a.1 r) (a.2 r)

theorem split_terms (f : Terms p → ℝ) :
    (∑ i,f ((Fintype.equivFin (Terms p)).symm i)) = ∑ g,∑ b,f (g,b) := by
  rw [Equiv.sum_comp (Fintype.equivFin (Terms p)).symm,Fintype.sum_prod_type]

theorem tensor_eval (P : RowLaw p) (x : Rows n p) (base : ℝ) (w : Tuple p → ℝ) :
    (tensor P n base w).eval P x =
      base + (∑ g,w g*uProduct P x g)/√(Dsize n p) := by
  unfold Tensor.eval tensor
  dsimp only
  rw [split_terms (fun a : Terms p => w a.1 * atomProduct P n a.1 a.2 *
    (entry P x (pick (labels a.1 0) (a.2 0)) *
      entry P x (pick (labels a.1 1) (a.2 1)) *
      entry P x (pick (labels a.1 2) (a.2 2))))]
  congr 2
  apply sum_congr rfl
  intro g _
  rw [← expansion P x g,mul_sum]
  apply sum_congr rfl
  intro b _
  simp [Fin.prod_univ_succ,mul_assoc]

def massPrice (M A : ℝ) := 660 + A*8*(1+4*M)^3

include mn mom
theorem tensor_mass (rs : goalRate n p ≤ 1) (base : ℝ) (w : Tuple p → ℝ)
    (mass : ∑ g, |w g| ≤ A) :
    (tensor P n base w).Bounded n (massPrice M A) := by
  have ap := (sum_nonneg (s:=univ) fun g _ => abs_nonneg (w g)).trans mass
  have size : 660 ≤ massPrice M A := le_add_of_nonneg_right (by positivity)
  refine ⟨?_,number size⟩
  unfold tensor
  dsimp only
  rw [split_terms (fun a : Terms p => |w a.1 * atomProduct P n a.1 a.2|)]
  have h (g : Tuple p) : ∑ b : Mask,|w g * atomProduct P n g b| ≤
      |w g| * 8 * (1+4*M)^3 := by
    simp_rw [abs_mul]
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (mask_bound mn mom rs g b) (abs_nonneg _)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    norm_num [Mask,Fintype.card_fun]
    ring
  refine (sum_le_sum fun g _ => h g).trans ?_
  rw [←sum_mul,←sum_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mass (by norm_num)) (by positivity)).trans
    (le_add_of_nonneg_left (by norm_num))

end Observed
end Cubic
end Osc
end HD44.Six
