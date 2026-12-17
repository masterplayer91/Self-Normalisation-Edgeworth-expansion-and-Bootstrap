import SelfNormalized.Section836Reserve
import SelfNormalized.Section836Tensor
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {c : ℝ}
def paddedAt (F : Matrix (Fin p) (Fin p) ℝ) (t L A : ℝ) (j : Fin p) :=
  (1:ℝ)/p + coeff (schedule L 10) (cover (padded F t) A) j

def paddedCost (K η c L A : ℝ) := 1+L*2^10*(genBudget K η c ((2*2^10)*A) + exp (1+(2*2^10)*A))

theorem padded_weights [NeZero p] (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ l,F i l*F j l)=correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lower : η ≤ gaussianMaxCDF F s) (upper : gaussianMaxCDF F s ≤ 1-η)
    (low : s-t ≤ c/√(logSize 1 p)) (ts : t ≤ s) (ln : 0 ≤ L) (an : 0 ≤ A) :
    (∀ j, (1:ℝ)/p ≤ paddedAt F t L A j) ∧
    (∑ j,paddedAt F t L A j) ≤ paddedCost K η c L A := by
  have b := coeff_total (padded_nn F t) an (schedule_budget ln 10)
  constructor
  · exact fun j => le_add_of_nonneg_right
      (coeff_nn (fun k => show 0 ≤ schedule L 10 k by unfold schedule;positivity)
        (cover_nn (padded_nn F t) an) j)
  unfold paddedAt paddedCost
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,
      mul_inv_cancel₀ pp.ne']
  exact add_le_add le_rfl (b.trans (mul_le_mul_of_nonneg_left
    (padded_budget (by positivity) (lower_count law fac kp ep eu cn lower upper low ts (by positivity))) (by positivity)))

variable {ι : Type*} [Fintype ι]
def jointWeights (F : Matrix (Fin p) (Fin p) ℝ) (t L A : ℝ) (w : Weights ι p) (j : Fin p) :=
  paddedAt F t L A j + tensorWeight w j

theorem joint_weights [NeZero p] (w : Weights ι p)
    (law : dataClass P M κ K) (fac : ∀ i j,(∑ l,F i l*F j l)=correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lower : η ≤ gaussianMaxCDF F s) (upper : gaussianMaxCDF F s ≤ 1-η)
    (low : s-t ≤ c/√(logSize 1 p)) (ts : t ≤ s) (ln : 0 ≤ L) (an : 0 ≤ A) :
    let ω := jointWeights F t L A w
    (∀ j, (1:ℝ)/p ≤ ω j) ∧ (∀ j,tensorWeight w j ≤ ω j) ∧
    (∀ j,coeff (schedule L 10) (cover (padded F t) A) j ≤ ω j) ∧
    (∑ j,ω j) ≤ paddedCost K η c L A+6 := by
  obtain ⟨h,g⟩ := padded_weights law fac kp ep eu cn lower upper low ts ln an
  refine ⟨fun j => (h j).trans (le_add_of_nonneg_right (tensor_nonneg w j)),
    fun j => le_add_of_nonneg_left ((by positivity : (0:ℝ)≤1/p).trans (h j)),
    fun j => le_trans (b:=paddedAt F t L A j) (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right (tensor_nonneg w j)),?_⟩
  unfold jointWeights
  rw [sum_add_distrib]
  exact add_le_add g (tensor_total w)
#print axioms joint_weights
end OrdinaryWildThreeHalves.Calibration.Endpoints
