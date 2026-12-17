import SelfNormalized.Section836Inversion
import SelfNormalized.Section836Sum
import SelfNormalized.Section836Tests
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c v T w Y U : ℝ}
variable {J : Finset (Fin p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {Z W l : ℝ} {d : Fin p → ℝ}
/-- Direct bound by the envelope in the summation argument. No lower
bound for the Gaussian intersection is assumed. -/
theorem block_price [NeZero n] [NeZero p] (ne : J.Nonempty)
    (d0 : D = logSize n p) (dom : ∀ j, D^3/n ≤ d j)
    (big : 96 ≤ fitDecay c κ*L^2) (cp : 0 < c) (kp : 0 < κ)
    (wn : 0 ≤ w) (an : 0 ≤ A) (hh : H^2 ≤ A*D) (U : ℝ)
    (kn : 0 ≤ K) (wnum : w ≤ K*(1+(J.card:ℝ))^9*(∑ j ∈ J,d j))
    (zn : 0 ≤ Z) (vn : 0 ≤ v) (density : v ≤ Z^J.card)
    (mass : 0 ≤ W) (mono : W ≤ upperIntersection F J l) :
    let b := band 4 D J.card
    let T := L*(1+J.card)*√D
    fitPrice J.card (b^4) H w c κ T U * W +
      removePrice J.card (fitDecay c κ) T b (b^4) v ≤
    (∑ j ∈ J,d j) * cover (padded F l) (inverseBase U κ c A K Z) J := by
  subst D
  have dn := zero_le_one.trans (logSize_ge_one n p)
  have a : 24*4 ≤ fitDecay c κ*L^2 := by linarith only [big]
  have g : W ≤ joint (padded F l) J :=
    mono.trans ((le_add_of_nonneg_right (by unfold reserve;positivity)).trans (padded_joint F l J))
  have lt : exp (-logSize n p) ≤ ∑ j ∈ J,d j := by
    obtain ⟨j,hj⟩ := ne
    exact exp_size.trans ((dom j).trans (single_le_sum (f:=d)
      (fun i _ => (by positivity : 0 ≤ logSize n p^3/n).trans (dom i)) hj))
  exact inversion_price (card_pos.mpr ne) dn (by norm_num : (1:ℝ) ≤ 4) a cp kp
    wn an hh U kn wnum (by norm_num : (2:ℝ)*(1+1) ≤ 4)
    (padded_floor (n:=n) F l J) lt zn vn density mass g

theorem combine_local {x y z : ℝ} (ne : J.Nonempty)
    (dn : ∀ j,0 ≤ d j) (an : 0 ≤ a) (bn : 0 ≤ B)
    (raw : |x-y| ≤ (∑ j ∈ J,d j)*cover (padded F l) a J)
    (freeze : |y-z| ≤ (∑ j ∈ J,d j)*cover (padded F l) B J) :
    |x-z| ≤ (∑ j ∈ J,d j)*cover (padded F l) (2*(a+B)) J := by
  refine (abs_sub_le x y z).trans ((add_le_add raw freeze).trans ?_)
  unfold cover
  rw [←mul_add,←add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (merge_power (card_pos.mpr ne) an bn) (joint_nn (padded_nn _ _) J))
    (sum_nonneg fun j _ => dn j)
#print axioms block_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
