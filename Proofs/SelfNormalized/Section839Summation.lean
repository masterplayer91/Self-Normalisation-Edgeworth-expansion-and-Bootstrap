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

theorem absolute_partial {u:Finset (Fin p)→ℝ} (m:ℕ) :
    |partialSum u univ m| ≤ ∑J,|u J|:=by
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=∑k∈range (m+1),∑J:Finset (Fin p),
    if J.card=k then |u J| else 0) ?_ ?_
  · apply sum_le_sum
    intro k _
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,←sum_filter,
      show univ.filter (fun J:Finset (Fin p)=>J.card=k) =
        (univ:Finset (Fin p)).powersetCard k by ext; simp]
    apply abs_sum_le_sum_abs
  · rw [sum_comm]
    exact sum_le_sum fun J _=>by rw [sum_ite_eq];split<;>simp [abs_nonneg]

theorem radius_bill (bn:0<b) (bu:b≤1) (zn:0≤z) (cn:0≤C) :
    √b*radius C z ≤ C*(b+2*z):=by
  have a: √b ≤ 1:=by simpa using sqrt_le_sqrt bu
  have v:=sq_nonneg (√b-√z)
  rw [sub_sq,sq_sqrt bn.le,sq_sqrt zn] at v
  unfold radius
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [v,zn,bn,mul_le_of_le_one_left zn a]) cn

theorem aggregate (lb:1≤L) (dn:∀j,0≤d j)
    (bn:0<b) (bu:b≤1) (cn:0≤C) (an:0≤A) (m:ℕ)
    {u W: Finset (Fin p)→ℝ} (wn:∀J,0≤W J)
    (en:∀J, |u J|≤A*radius C (∑j∈J,d j)*W J)
    (ww:∑J,W J ≤ H) (ws:∑j, coeff (schedule L 10) W j*d j ≤ (1+K)*b) :
    |partialSum u univ m| ≤ A*C*(H+2*(1+K))*√b:=by
  rw [←sum_toll] at ws
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr bn)
  refine (mul_le_mul_of_nonneg_left (absolute_partial m) (sqrt_nonneg b)).trans ?_
  rw [mul_sum]
  refine le_trans (b:=∑J,A*C*(b*W J+2*toll (schedule L 10) d W J)) ?_ ?_
  · apply sum_le_sum
    intro J _
    have nn:0≤∑j∈J,d j:=sum_nonneg fun j _=>dn j
    have so:1≤schedule L 10 (J.card+1):=one_le_mul_of_one_le_of_one_le lb
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    apply (mul_le_mul_of_nonneg_left (en J) (sqrt_nonneg b)).trans
    calc
      _ = A*(√b*radius C (∑j∈J,d j))*W J:=by ring
      _ ≤ A*(C*(b+2*(∑j∈J,d j)))*W J:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radius_bill bn bu nn cn) an) (wn J)
      _ = A*C*(b*W J + 2*((∑j∈J,d j)*W J)):=by ring
      _ ≤ _:=by
        unfold toll
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left nn so) (wn J)) (by norm_num))) (by positivity)
  · rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ww bn.le)
      (mul_le_mul_of_nonneg_left ws (show (0:ℝ)≤2 by norm_num))) (show 0≤A*C by positivity)).trans_eq ?_
    have t:=sq_sqrt bn.le
    linear_combination -A*C*(H+2*(1+K))*t
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
