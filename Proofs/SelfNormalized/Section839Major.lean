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

def enlarge (A C:ℝ):=(1+2*A*C)*exp 1
theorem exp_card (k:ℕ):1+(k:ℝ)≤(exp 1)^k:=by
  rw [←exp_nat_mul, mul_one,add_comm]
  exact add_one_le_exp _

theorem enlarge_ge (an:0≤A) (cn:0≤C) : 1≤enlarge A C:=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (one_le_exp_iff.mpr zero_le_one)

theorem major (an:0≤A) (cn:0≤C) (zn:0≤z) (hk:1≤k) :
    A*radius C z ≤ (1+z)*enlarge A C ^ k ∧
    (z≤k → A*radius C z ≤ enlarge A C ^ k):=by
  have d:1≤1+2*A*C:=le_add_of_nonneg_right (by positivity)
  have u:√z≤1+z:=by nlinarith [sq_sqrt zn,sq_nonneg (√z-1)]
  have e:A*radius C z ≤ 2*A*C*(1+z):=by
    unfold radius
    linarith only [mul_le_mul_of_nonneg_left (show √z+z ≤ 2*(1+z) by linarith)
      (mul_nonneg an cn)]
  have q:2*A*C ≤ (1+2*A*C)^k:=le_trans (le_add_of_nonneg_left zero_le_one)
    (le_self_pow₀ d (Nat.ne_of_gt hk))
  unfold enlarge
  rw [mul_pow]
  have o:=exp_card k
  refine ⟨e.trans ?_,fun h=>e.trans ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (q.trans (le_mul_of_one_le_right (by positivity)
      ((le_add_of_nonneg_right (Nat.cast_nonneg k)).trans o))) (by positivity)
  · exact mul_le_mul q ((add_le_add le_rfl h).trans o) (by positivity) (by positivity)

theorem keep_fee (lo:1≤L) (dn:∀i,0≤d i) (js:J⊆ordinarySet (schedule L 10) d) :
    ∑i∈J,d i ≤ J.card:=by
  have so:1≤schedule L 10 1:=one_le_mul_of_one_le_of_one_le lo
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  simpa using sum_le_sum (s:=J) (fun i hi=>
    (le_mul_of_one_le_left (dn i) so).trans (ordinary_keep (js hi)))

theorem enveloped {g:Finset (Fin p)→ℝ} (an:0≤A) (cn:0≤C) (dn:∀i,0≤d i)
    (lo:1≤L) (bu:enlarge A C * Response.weight≤U)
    (en:∀J,|g J|≤ A*radius C (∑i∈J,d i)*cover (padded F l) Response.weight J) :
    (∀ J ⊆ ordinarySet (schedule L 10) d, J.Nonempty → |g J|≤cover (padded F l) U J) ∧
    (∀ J:Finset (Fin p),J.Nonempty → |g J|≤(1+∑i∈J,d i)*cover (padded F l) U J):=by
  have sub (J:Finset (Fin p)):enlarge A C ^ J.card *cover (padded F l) Response.weight J≤
      cover (padded F l) U J:=by
    unfold cover
    rw [←mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans (enlarge_ge an cn)) Response.wpos) bu _)
      (joint_nn (padded_nn F l) _)
  have n (J:Finset (Fin p)):0≤∑i∈J,d i:=sum_nonneg fun j _=>dn j
  constructor
  · intro J js jn
    exact (en J).trans ((mul_le_mul_of_nonneg_right ((major an cn (n J)
      (card_pos.mpr jn)).2 (keep_fee lo dn js)) (cover_nn (padded_nn F l) Response.wpos J)).trans (sub J))
  · intro J jn
    refine (en J).trans ((mul_le_mul_of_nonneg_right ((major an cn (n J)
      (card_pos.mpr jn)).1) (cover_nn (padded_nn F l) Response.wpos J)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub J) (add_nonneg zero_le_one (n J))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
