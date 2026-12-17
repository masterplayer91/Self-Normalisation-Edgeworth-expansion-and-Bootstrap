import SelfNormalized.Section835Energy
import SelfNormalized.Section835Short
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {I J : Finset (Fin n)} {x w y : Fin n → ℝ} {a b : ℝ}

def goodFourth (x y : Fin n → ℝ) (I : Finset (Fin n)) (D r H : ℝ) :=
  0 < len I y ∧
  ∀ i, D^3*(axis I y i)^4 ≤ H*(min 1 (r*(x i)^4)+r)

theorem guarded [NeZero n] (g : GramTable J x w a) (b : ℝ)
    (bw : ∀ i, |w i| ≤ B) (sub : J ⊆ I) (small : ∀ i ∈ I, r*(x i)^4 ≤ 1)
    (dn : 0 ≤ D) (eq : r = D^3/(n:ℝ)^2) :
    goodFourth x (fitLine x w a b) I D r (energyConst B) := by
  have np : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have l := (g.lower sub b).trans_eq (len_sq I _).symm
  have pos : 0 < len I (fitLine x w a b) := by
    unfold len
    exact sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (g.lower sub b))
  refine ⟨pos,fun i => ?_⟩
  by_cases hi : i ∈ I
  · rw [axis, if_pos hi, min_eq_right (small i hi)]
    exact leverage_four (x:=x i) (bw i) l pos dn eq
  · rw [axis, if_neg hi,zero_pow (by norm_num : 4 ≠ 0),mul_zero]
    have rn : 0 ≤ r := eq.symm ▸ (show 0 ≤ D^3/(n:ℝ)^2 by positivity)
    exact mul_nonneg (by unfold energyConst;positivity)
      (add_nonneg (le_min zero_le_one (by positivity)) rn)

theorem goodFourth.apply (h : goodFourth x y I D r H)
    (hn : 0 ≤ H) (rn : 0 ≤ r) (rs : r ≤ 1) (sz : n*r ≤ 1)
    (dn : 0 < D) (an : 0 ≤ A) (dp : 0 < δ)
    (sq : (1+s)^2 ≤ A*D) (large : A^2*(2*H) ≤ δ^4*D) :
    (∀ i, (1+s)*|axis I y i| ≤ δ) ∧
    C*(1+s)^3*(∑ i, |axis I y i|^3) ≤
       skewCost C A H*(1+∑ i, min 1 (r*(x i)^4)) := by
  constructor
  · intro i
    apply leverage dn dp sq large
    refine (h.2 i).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (min_le_left ..) rs).trans_eq (by norm_num)) hn
  · apply skew_absorb _ (axis_unit h.1) (sum_nonneg fun _ _ => le_min zero_le_one (by positivity)) dn an sq
    have fee := sum_le_sum (s:=univ) fun i _ => h.2 i
    rw [←mul_sum,←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at fee
    exact fee.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl sz) hn)
#print axioms goodFourth.apply
#print axioms guarded
end OrdinaryWildThreeHalves.Calibration.Endpoints
