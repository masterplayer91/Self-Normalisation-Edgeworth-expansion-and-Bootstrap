import SelfNormalized.Section836Count
import SelfNormalized.Section835Main
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000

variable {ω d : Fin p → ℝ} {R b : ℝ} {x : Rows n p}
variable {w : Finset (Fin p) → ℝ} {u : ℕ → ℝ}

def feeCol (r b : ℝ) (x : Rows n p) (j : Fin p) := r*rowFourth x j + b

theorem fees (rn : 0 ≤ r) (kn : 0 ≤ K) (rp : 0 ≤ R)
    (wn : ∀ J, 0 ≤ w J) (un : ∀ k, 0 ≤ u k) (ws : ∑ j,ω j ≤ C)
    (dom : ∀ j, coeff u w j ≤ ω j) (bb : bill R K r ω x ≤ b) :
    R ≤ b ∧ (∀ j, 0 ≤ feeCol r b x j) ∧
    (∑ j, coeff u w j*feeCol r b x j) ≤ (1+C)*b := by
  have nn (j) := coeff_nn un wn j
  have on (j) := (nn j).trans (dom j)
  have f (j : Fin p) : 0 ≤ r*rowFourth x j := by unfold rowFourth;positivity
  have v (j : Fin p) : r*rowFourth x j ≤ column K r (fun y => y j) x := by
    refine le_add_of_nonneg_right ?_
    unfold paid
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg kn (sum_nonneg fun _ _ =>
      le_min zero_le_one (by positivity))))
  have nd : 0 ≤ ∑ j,ω j*column K r (fun y => y j) x :=
    sum_nonneg (fun j _ => mul_nonneg (on j) ((f j).trans (v j)))
  have rb := (le_add_of_nonneg_right nd).trans bb
  have bn := rp.trans rb
  refine ⟨rb,fun j => add_nonneg (f j) bn,?_⟩
  have a := sum_le_sum (s:=univ) (fun j _ => mul_le_mul (dom j) (v j) (f j) (on j))
  have q := mul_le_mul_of_nonneg_right ((sum_le_sum (s:=univ) (fun j _ => dom j)).trans ws) bn
  unfold feeCol
  simp_rw [mul_add,sum_add_distrib,←sum_mul]
  unfold bill at bb
  linarith only [a,q,bb,rp]

theorem weight_dom (F : Matrix (Fin p) (Fin p) ℝ) (t L A : ℝ) (j : Fin p) :
    coeff (schedule L 10) (cover (gaussianAtoms F t) A) j ≤ weightsAt F t L A j :=
  le_add_of_nonneg_left (by positivity)

def ordinarySet (u : ℕ → ℝ) (d : Fin p → ℝ) :=
  univ.filter fun j => u 1 * d j ≤ 1

theorem ordinary_lost {j : Fin p} :
    j ∉ ordinarySet u d → 1 < u 1*d j := by simp [ordinarySet]

theorem ordinary_keep {j : Fin p} :
    j ∈ ordinarySet u d → u 1*d j ≤ 1 := by simp [ordinarySet]

theorem deletion_threshold {j : Fin p}
    (up : 0 < u 1) (small : b ≤ 1/(2*u 1))
    (out : j ∈ (ordinarySet u (feeCol r b x))ᶜ) :
    1/(2*u 1) ≤ r*∑ i,(x i j)^4 := by
  have h := ordinary_lost (mem_compl.mp out)
  unfold feeCol rowFourth at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h,(le_div_iff₀ (by positivity)).mp small]

#print axioms fees
end OrdinaryWildThreeHalves.Calibration.Endpoints
