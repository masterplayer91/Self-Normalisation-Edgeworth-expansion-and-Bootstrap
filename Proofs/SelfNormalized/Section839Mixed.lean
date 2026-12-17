import SelfNormalized.Section839Columns
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

namespace Columns
theorem cov_abs (h:Columns P y D C d) {i j:Fin p} (hi:d i≤z) (hj:d j≤z) :
    D*|crossTotal (centered y) i j/n-correl P i j| ≤ C*√z:=by
  have zn:0≤z:=(h.dn i).trans hi
  have cn:=zero_le_one.trans h.co
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow,sq_sqrt zn]
  exact (h.cov i j).trans (mul_le_mul (by nlinarith [h.co]) (max_le hi hj)
    (le_max_of_le_left (h.dn i)) (sq_nonneg _))

theorem gram [NeZero n] (h:Columns P y D C d) {i j:Fin p} (hi:d i≤z) (hj:d j≤z) :
    D*|gramDiff P y i j| ≤ radius C z:=by
  have dp:=zero_lt_one.trans_le h.dd
  have cn:=zero_le_one.trans h.co
  change D*|crossTotal y i j/n-correl P i j| ≤ _
  rw [cross_bias,add_sub_right_comm,radius,mul_add]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) dp.le).trans ?_
  rw [mul_add,abs_mul]
  refine add_le_add (h.cov_abs hi hj) ?_
  have t:=mul_le_mul_of_nonneg_left
    (sq_nonneg (|rawTotal y i/n|-|rawTotal y j/n|)) dp.le
  rw [sub_sq,sq_abs,sq_abs] at t
  linarith only [t,(h.mean i).trans (mul_le_mul_of_nonneg_left hi cn),
    (h.mean j).trans (mul_le_mul_of_nonneg_left hj cn)]

theorem power (h:Columns P y D C d) {j:Fin p} (hj:d j≤z) :
    ∑i, (centeredDesign id y i j)^2 ≤ 1+C*√z:=by
  have w:=h.cov_abs hj hj
  rw [h.diag] at w
  have e: (∑i, (centeredDesign id y i j)^2)=crossTotal (centered y) j j/n:=by
    simp_rw [show ∀i,centeredDesign id y i j=centered y i j/√n from fun _=>rfl,
      div_pow,sq_sqrt (Nat.cast_nonneg _)]
    rw [←sum_div];simp only [crossTotal,sq]
  rw [e]
  linarith only [(le_abs_self _).trans
    ((le_mul_of_one_le_left (abs_nonneg _) h.dd).trans w)]

theorem bil (h:Columns P y D C d) {i j:Fin p} (hi:d i≤z) (hj:d j≤z) :
    D^3*∑a,(centeredDesign id y a i * centeredDesign id y a j)^2 ≤ C*z:=by
  have dp:=zero_lt_one.trans_le h.dd
  have cn:=zero_le_one.trans h.co
  have v:=sum_le_sum (s:=univ) (fun a _=>show
    2*(centeredDesign id y a i * centeredDesign id y a j)^2 ≤
      centeredDesign id y a i^4 + centeredDesign id y a j^4 by
    nlinarith [sq_nonneg (centeredDesign id y a i^2-centeredDesign id y a j^2)])
  rw [sum_add_distrib,←mul_sum] at v
  linarith only [mul_le_mul_of_nonneg_left v (show 0≤D^3 by positivity),
    (h.pow4 i).trans (mul_le_mul_of_nonneg_left hi cn),
    (h.pow4 j).trans (mul_le_mul_of_nonneg_left hj cn)]

theorem mixed (h:Columns P y D C d) {j:Fin p} (hj:d j≤z) (v:Fin n→ℝ)
    (hv:q^2*∑a,v a^2 ≤ C*z) :
    q*|∑a,centeredDesign id y a j * v a| ≤ radius C z:=by
  have cn:=zero_le_one.trans h.co
  have zn:0≤z:=(h.dn j).trans hj
  apply le_of_sq_le_sq _ (radius_nn cn zn)
  rw [mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left
    (sum_mul_sq_le_sq_mul_sq univ (fun a=>centeredDesign id y a j) v) (sq_nonneg q)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul (h.power hj) hv (by positivity) (by positivity)).trans ?_
  unfold radius
  rw [mul_pow,add_sq,sq_sqrt zn]
  linarith only [show C*z ≤ C^2*z from mul_le_mul_of_nonneg_right
      (by nlinarith [h.co]) zn, show 0≤C^2*√z*z by positivity, show 0≤C^2*z^2 by positivity]

theorem cubic (h:Columns P y D C d) {i j u:Fin p} (hi:d i≤z) (hj:d j≤z) (hu:d u≤z) :
    (√D)^3*|∑a,c3 y i j u a| ≤ radius C z:=by
  simp only [c3,mul_assoc]
  apply h.mixed hi (fun a=>centeredDesign id y a j*centeredDesign id y a u)
  rw [←pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt (zero_le_one.trans h.dd)]
  exact h.bil hj hu
end Columns
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
