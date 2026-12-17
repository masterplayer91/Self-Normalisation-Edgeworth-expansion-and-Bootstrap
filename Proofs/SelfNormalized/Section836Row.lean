import SelfNormalized.Section836Extract
import SelfNormalized.Section835Twice
import SelfNormalized.Section835Bias
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {x y : Rows n p}

theorem scaled_fourth [NeZero n] (J : Fin k → Fin p) (i : Fin n) (j : Fin k)
    (fit : y=x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y=draw x w) (dn : 0 ≤ D) :
    D^3*(centeredDesign J y i j)^4 ≤ (16+256*B^4)*colRisk D x (J j) := by
  have a : (centered y i (J j))^4 ≤ (16+256*B^4)*rowFourth x (J j) :=
    (single_le_sum (s:=univ) (f:=fun l => (centered y l (J j))^4)
      (fun _ _ => by positivity) (mem_univ i)).trans (twice_power (J j) fit)
  change D^3*(centered y i (J j)/√(n:ℝ))^4 ≤ _
  rw [div_pow,show (√(n:ℝ))^4=(n:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by positivity)]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (show 0 ≤ D^3/(n:ℝ) by positivity) :
      D^3/(n:ℝ)^2*rowFourth x (J j) ≤ colRisk D x (J j)) (by positivity))
  exact le_trans (show D^3*((centered y i (J j))^4/(n:ℝ)^2) = D^3/(n:ℝ)^2 * (centered y i (J j))^4 by ring).le
    ((mul_le_mul_of_nonneg_left a (show 0 ≤ D^3/(n:ℝ)^2 by positivity)).trans_eq (by ring))

theorem small_coordinate {a d : ℝ} (dd : 1 ≤ D) (dn : 0 ≤ d)
    (cost : D^3*a^4 ≤ (16+256*B^4)*d)
    (size : (1+2*B)^4*L^4*(16+256*B^4) ≤ A)
    (pass : A*(1+(k:ℝ))^10*d ≤ 1) :
    (1+(k:ℝ))*a^2*((L*(1+k)*√D)^2)*(1+2*B)^2 ≤ 1 := by
  have dp := zero_lt_one.trans_le dd
  have kp : (1:ℝ) ≤ 1+k := le_add_of_nonneg_right (by positivity)
  have an : 0 ≤ A := (by positivity : 0 ≤ (1+2*B)^4*L^4*(16+256*B^4)).trans size
  have e : (L*(1+(k:ℝ))*√D)^2 = L^2*(1+(k:ℝ))^2*D := by
    rw [mul_pow,mul_pow,sq_sqrt dp.le]
  rw [e]
  apply le_of_sq_le_sq _ zero_le_one
  calc
    _ = (1+(k:ℝ))^6*((1+2*B)^4*L^4)*(D^2*a^4) := by ring
    _ ≤ (1+(k:ℝ))^6*((1+2*B)^4*L^4)*((16+256*B^4)*d) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ dd (by decide : 2 ≤ 3)) (by positivity)).trans cost) (by positivity)
    _ = ((1+2*B)^4*L^4*(16+256*B^4))*(1+(k:ℝ))^6*d := by ring
    _ ≤ A*(1+(k:ℝ))^10*d := mul_le_mul_of_nonneg_right
      (mul_le_mul size (pow_le_pow_right₀ kp (by decide)) (by positivity) an) dn
    _ ≤ 1^2 := by simpa using pass

theorem row_small {T : ℝ} (a v : Fin k → ℝ) (bn : 0 ≤ B)
    (h : ∀ j, (1+(k:ℝ))*(a j)^2*T^2*(1+2*B)^2 ≤ 1)
    (hv : OrdinaryWildThreeHalves.energy v ≤ T^2) :
    |∑ j,a j*v j| *(2*B) ≤ π ∧ (∑ j,a j*v j)^2 ≤ 1 := by
  have p := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [←sum_mul,←sum_mul,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p
  have b := (sum_mul_sq_le_sq_mul_sq univ a v).trans
    (mul_le_mul_of_nonneg_left hv (sum_nonneg fun _ _ => sq_nonneg _))
  have u := mul_le_mul_of_nonneg_right b (sq_nonneg (1+2*B))
  have w : (∑ j,a j*v j)^2*(1+2*B)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+(k:ℝ) by positivity)
    linarith only [p,mul_le_mul_of_nonneg_left u (show 0 ≤ 1+(k:ℝ) by positivity)]
  have c : |∑ j,a j*v j| *(1+2*B) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa only [mul_pow,sq_abs,one_pow] using w
  have pc := Real.sin_le (show 0 ≤ π/2 by positivity)
  rw [Real.sin_pi_div_two] at pc
  exact ⟨by linarith only [c,abs_nonneg (∑ j,a j*v j),pc],
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ 1+2*B))).trans w⟩
#print axioms row_small
end OrdinaryWildThreeHalves.Calibration.Endpoints
