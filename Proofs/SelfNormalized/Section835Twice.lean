import SelfNormalized.Section835Scatter
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {x y : Rows n p} {w : Fin n → ℝ}
def rowFourth (x : Rows n p) (j : Fin p) := ∑ i,(x i j)^4

theorem center_power [NeZero n] (x : Rows n p) (j : Fin p) :
    rowFourth (centered x) j ≤ 16*rowFourth x j := by
  let a := (∑ i, x i j)/(n:ℝ)
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have jj := jensen x (fun row => row j)
  change a^4 ≤ rowFourth x j / n at jj
  have h := (le_div_iff₀ np).mp jj
  have z := sum_le_sum (s:=univ) (fun i _ => four_shift (x i j) a)
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  unfold rowFourth at h
  change (∑ i,(x i j-a)^4) ≤ 16*(∑ i,(x i j)^4)
  linarith only [z,h]

def scatterCoeff (B : ℝ) := (B^2+1)^2*(16+256*B^4)

theorem twice_power [NeZero n] (j : Fin p)
    (fit : y = x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y = draw x w) :
    rowFourth (centered y) j ≤ (16+256*B^4)*rowFourth x j := by
  have base : 0 ≤ rowFourth x j := sum_nonneg fun _ _ => by positivity
  rcases fit with rfl | ⟨w,bw,rfl⟩
  · exact (center_power _ j).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) base)
  have d : rowFourth (draw x w) j ≤ B^4*rowFourth (centered x) j := by
    unfold rowFourth draw weighted
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have c := pow_le_pow_left₀ (abs_nonneg _) (bw i) 4
    rwa [show |w i|^4 = (w i)^4 by rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]] at c
  have h := d.trans (mul_le_mul_of_nonneg_left (center_power x j) (by positivity))
  linarith only [center_power (draw x w) j,h,base]

theorem scale_twice [NeZero n] (j : Fin p)
    (fit : y = x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y = draw x w) :
    scatterScale B y j ≤ 1/(n:ℝ) + scatterCoeff B/(n:ℝ)^2*rowFourth x j := by
  have a := twice_power j fit
  unfold scatterScale
  apply add_le_add le_rfl
  calc
    _ = (B^2+1)^2/(n:ℝ)^2*rowFourth (centered y) j := by
      unfold rowFourth
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left a (show 0 ≤ (B^2+1)^2/(n:ℝ)^2 by positivity)).trans_eq
      (by unfold scatterCoeff;ring)

def scatterRisk (x y : Rows n p) (D B : ℝ) (j : Fin p) :=
  2*D^2*(scatterMean y j-1)^2 +
    72*(D^3/n + scatterCoeff B*(D^3/(n:ℝ)^2*rowFourth x j))

theorem twice_bound [NeZero n] (j : Fin p) (dp : 0 < D)
    (fit : y = x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y = draw x w)
    (ok : w ∉ scatterBad D B y) :
    D^2*(squares y w j - 1)^2 ≤ scatterRisk x y D B j := by
  refine (scatter_control dp ok j).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (scale_twice j fit)
    (show 0 ≤ 72*D^3 by positivity)).trans_eq (by ring)

#print axioms twice_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
