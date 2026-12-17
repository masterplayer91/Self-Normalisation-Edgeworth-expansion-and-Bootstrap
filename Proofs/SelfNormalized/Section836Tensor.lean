import SelfNormalized.Section836Budget
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ι : Type*} [Fintype ι]
variable (w : Weights ι p)
variable {b α β : ℝ} {x : Rows n p} {ω : Fin p → ℝ}

def attachMass (idx : ι → Fin p) (l : ι → ℝ) (j : Fin p) :=
    ∑ a, if idx a = j then l a else 0

theorem attach_sum (idx : ι → Fin p) (l : ι → ℝ) (v : Fin p → ℝ) :
    (∑ j, attachMass idx l j * v j) = ∑ a,l a * v (idx a) := by
  unfold attachMass
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def absCoef (i : ι) := |w.q i|+|w.c i|
def tensorWeight (j : Fin p) :=
  attachMass w.i (absCoef w) j + attachMass w.j (absCoef w) j + attachMass w.k (absCoef w) j

theorem tensor_nonneg (j : Fin p) : 0 ≤ tensorWeight w j := by
  have a (idx : ι → Fin p) : 0 ≤ attachMass idx (absCoef w) j :=
    sum_nonneg (fun i _ => by unfold absCoef;split_ifs <;> positivity)
  exact add_nonneg (add_nonneg (a _) (a _)) (a _)

theorem tensor_action (v : Fin p → ℝ) :
    (∑ j,tensorWeight w j*v j) =
      ∑ a,absCoef w a*(v (w.i a)+v (w.j a)+v (w.k a)) := by
  unfold tensorWeight
  simp only [add_mul,mul_add,sum_add_distrib,attach_sum]

theorem tensor_total : ∑ j,tensorWeight w j ≤ 6 := by
  have h := tensor_action w (fun _ => 1)
  simp only [absCoef,mul_one,add_mul,mul_add,sum_add_distrib] at h
  have a := w.q1
  have b := w.c1
  unfold mass at a b
  linarith only [h,a,b]

theorem tensor_rows (x : Rows n p) :
    (∑ i,w.forms.envelope (x i)) = ∑ j,tensorWeight w j * rowFourth x j := by
  rw [tensor_action]
  unfold Forms.envelope
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Weights.forms,absCoef,rowFourth,←mul_sum,sum_add_distrib]

theorem tensor_limit [NeZero n] (dn : 0 ≤ D) (kn : 0 ≤ K)
    (ow : ∀ j,tensorWeight w j ≤ ω j)
    (small : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b) :
    D^3/(n:ℝ)^2*(∑ i,w.forms.envelope (x i)) ≤ b ∧
    D^3/(n:ℝ)^2*(∑ i,w.forms.envelope (centered x i)) ≤ 16*b := by
  let r := D^3/(n:ℝ)^2
  have a : r*(∑ i,w.forms.envelope (x i)) ≤ b := by
    rw [tensor_rows,mul_sum]
    refine le_trans ?_ ((le_add_of_nonneg_left (by positivity : 0 ≤ D^3/(n:ℝ))).trans small)
    refine sum_le_sum (fun j _ => ?_)
    have f : r*rowFourth x j ≤ column K r (fun v => v j) x := by
      refine le_add_of_nonneg_right ?_
      unfold paid
      exact sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg kn (sum_nonneg fun _ _ =>
        le_min zero_le_one (by unfold r;positivity))))
    rw [mul_left_comm]
    exact mul_le_mul (ow j) f (by unfold r rowFourth;positivity) ((tensor_nonneg w j).trans (ow j))
  refine ⟨a,le_trans ?_ (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤16))⟩
  rw [tensor_rows,tensor_rows,mul_left_comm (16:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left (center_power x j) (tensor_nonneg w j)
#print axioms tensor_limit
end OrdinaryWildThreeHalves.Calibration.Endpoints
