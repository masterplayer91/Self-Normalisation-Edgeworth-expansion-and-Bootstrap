import SelfNormalized.Section836Count
import SelfNormalized.Section836Scale
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {F : Matrix (Fin p) (Fin p) ℝ} {z : ℝ}

/-- A deterministic majorant for absolute smoothing errors. This is
an auxiliary weight only. It does not change either bootstrap law. -/
def reserve (J : Finset (Fin p)) : ℝ := (1/(p:ℝ))^J.card

def padded (F : Matrix (Fin p) (Fin p) ℝ) (l : ℝ) (J : Finset (Fin p)) :=
  gaussianAtoms F l J + reserve J

theorem padded_nn (F : Matrix (Fin p) (Fin p) ℝ) (l : ℝ) (J : Finset (Fin p)) :
    0 ≤ padded F l J := add_nonneg (atoms_pos _ _ _) (by unfold reserve;positivity)

theorem padded_joint (F : Matrix (Fin p) (Fin p) ℝ) (l : ℝ) (J : Finset (Fin p)) :
    upperIntersection F J l + reserve J ≤ joint (padded F l) J := by
  rw [← atoms_are_intersections]
  unfold joint padded
  simp only [add_mul,sum_add_distrib]
  refine add_le_add le_rfl ?_
  have h : ∀ U : Finset (Fin p), 0 ≤ reserve U*(if J ⊆ U then (1:ℝ) else 0) :=
    fun _ => by unfold reserve;split_ifs <;> positivity
  simpa using single_le_sum (s:=univ) (fun i _ => h i) (mem_univ J)

theorem reserve_budget [NeZero p] (zn : 0 ≤ z) :
    generating (reserve (p:=p)) z ≤ exp (1+z) := by
  let a := 1/(p:ℝ)*(1+z)
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have id : generating (reserve (p:=p)) z = (1+a)^p := by
    have h := prod_one_add (s:=(univ : Finset (Fin p))) (f:=fun _ => a)
    have e : (univ : Finset (Fin p)).powerset = univ := by ext; simp
    rw [e] at h
    simpa only [prod_const,card_univ,Fintype.card_fin,a,mul_pow,generating,reserve] using h.symm
  rw [id,add_comm]
  refine (pow_le_pow_left₀ (by unfold a;positivity) (add_one_le_exp a) p).trans ?_
  rw [←Real.exp_nat_mul,show (p:ℝ)*a = 1+z by unfold a;field_simp]

theorem padded_budget [NeZero p] (zn : 0 ≤ z) (h : generating (gaussianAtoms F t) z ≤ K) :
    generating (padded F t) z ≤ K+exp (1+z) := by
  unfold generating padded
  simp only [add_mul,sum_add_distrib]
  exact add_le_add h (reserve_budget zn)

theorem padded_floor [NeZero n] [NeZero p] (F : Matrix (Fin p) (Fin p) ℝ) (l : ℝ)
    (J : Finset (Fin p)) :
    exp (-1*J.card*logSize n p) ≤ joint (padded F l) J := by
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have np : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have h : log p ≤ logSize n p := by unfold logSize; linarith [Real.log_nonneg np]
  have non : 0 ≤ upperIntersection F J l := measureReal_nonneg
  refine le_trans ?_ ((le_add_of_nonneg_left non).trans (padded_joint F l J))
  unfold reserve
  rw [show (1:ℝ)/p = exp (-log p) by rw [exp_neg,exp_log pp,one_div],
    ←Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) J.card)]
#print axioms padded_floor
#print axioms padded_budget
end OrdinaryWildThreeHalves.Calibration.Endpoints
