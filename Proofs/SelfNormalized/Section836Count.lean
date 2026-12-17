import SelfNormalized.Section836Atoms
import SelfNormalized.Section836Lower
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open ProbabilityTheory
open WildCountSupport.Specification (correl)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation gaussianWeight violations)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {c z : ℝ}

def genBudget (K η c z : ℝ) := exp ((((1+z)^K-1)*faceBudget K η c)/K)

theorem lower_count [NeZero p] (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ l,F i l*F j l)=correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lower : η ≤ gaussianMaxCDF F s) (upper : gaussianMaxCDF F s ≤ 1-η)
    (low : s-t ≤ c/√(logSize 1 p)) (ts : t ≤ s) (zn : 0 ≤ z) :
    generating (gaussianAtoms F t) z ≤ genBudget K η c z := by
  have sum := shifted_tails law fac kp ep eu cn lower upper low ts
  cases p with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ p =>
    let G := gaussianAtoms F t
    have h := gaussian_class_from_data P law
    have u := WildCountSupport.GaussianCountClosure.countHolder_intervals P F kp h.1 h.2 fac
      (fun _ => Set.Iic t) (fun _ => Set.ordConnected_Iic) (fun _ => measurableSet_Iic)
    let a := (1+z)^K-1
    have an : 0 ≤ a := sub_nonneg.mpr (Real.one_le_rpow (by linarith) kp.le)
    have nn : 0 ≤ a*normalTail t := mul_nonneg an measureReal_nonneg
    have b (j : Fin (p+1)) : (1+a*joint G {j})^(K⁻¹) ≤ exp (a*normalTail t/K) := by
      rw [atom_face law fac,div_eq_mul_inv,Real.exp_mul]
      refine Real.rpow_le_rpow (by linarith only [nn]) ?_ (inv_nonneg.mpr kp.le)
      linarith only [Real.add_one_le_exp (a*normalTail t)]
    have d (j : Fin (p+1)) : 0 ≤ (1+a*joint G {j})^(K⁻¹) :=
      Real.rpow_nonneg (add_nonneg zero_le_one
        (mul_nonneg an (joint_nn (atoms_pos F t) _))) _
    have z₁ : generating G z ≤ ∏ j, (1+a*joint G {j})^(K⁻¹) := u.transform z zn
    refine z₁.trans ((prod_le_prod (fun j _ => d j) (fun j _ => b j)).trans ?_)
    rw [prod_const,card_univ,Fintype.card_fin,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [←mul_div_assoc]
    rw [mul_left_comm (↑(p+1:ℕ):ℝ) a]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sum an) kp.le

def weightsAt (F : Matrix (Fin p) (Fin p) ℝ) (t L A : ℝ) (j : Fin p) :=
  (1:ℝ)/p + coeff (schedule L 10) (cover (gaussianAtoms F t) A) j

def weightsCost (K η c L A : ℝ) := 1+L*2^10*genBudget K η c ((2*2^10)*A)

theorem gaussian_weights [NeZero p] (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ l,F i l*F j l)=correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lower : η ≤ gaussianMaxCDF F s) (upper : gaussianMaxCDF F s ≤ 1-η)
    (low : s-t ≤ c/√(logSize 1 p)) (ts : t ≤ s) (ln : 0 ≤ L) (an : 0 ≤ A) :
    (∀ j, (1:ℝ)/p ≤ weightsAt F t L A j) ∧
    (∑ j,weightsAt F t L A j) ≤ weightsCost K η c L A := by
  have b := coeff_total (atoms_pos F t) an (schedule_budget ln 10)
  constructor
  · exact fun j => le_add_of_nonneg_right
      (coeff_nn (fun k => show 0 ≤ schedule L 10 k by unfold schedule;positivity)
        (cover_nn (atoms_pos F t) an) j)
  unfold weightsAt weightsCost
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,
      mul_inv_cancel₀ pp.ne']
  exact add_le_add le_rfl (b.trans (mul_le_mul_of_nonneg_left
    (lower_count law fac kp ep eu cn lower upper low ts (by positivity)) (by positivity)))
#print axioms gaussian_weights
end OrdinaryWildThreeHalves.Calibration.Endpoints
