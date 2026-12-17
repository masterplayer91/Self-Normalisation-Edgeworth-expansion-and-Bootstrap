import SelfNormalized.Section839Rem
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

open EvenFit.One.Refit (density approximation density_mem)
open Response (double_price shellEvent)
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ}
variable {I:Fin k ↪ Fin p}

theorem transport [NeZero p] {A S:Set (Vec p)} (am:MeasurableSet A)
    (ea:A⊆E) (sa:A⊆S) (em:(fitStd p).real (E\A)≤μ)
    (ss:(fitStd p).real (S\A)≤μ)
    (learn:∀D:Set (Vec p),(fitStd p).real D≤μ → |rem P F I y s β ν V t D|≤H)
    (zero:|rem P F I y s β ν V 0 S|≤q)
    (one:|rem P F I y s β ν V 1 S|≤q):
    |rem P F I y s β ν V t E-rem P F I y s β ν V s S|≤2*H+|t-s| *(2*q):=by
  refine (abs_sub_le _ (rem P F I y s β ν V t S) _).trans
    (add_le_add (subset_slabs am ea sa em ss learn) ?_)
  rw [rem_time P F I y s β ν V t s S,abs_mul]
  exact mul_le_mul_of_nonneg_left ((show ∀ a b : ℝ, |a-b|≤|a|+|b| from fun a b=>by simpa using abs_sub_le a 0 b) _ _ |>.trans ((add_le_add one zero).trans_eq
    (two_mul _).symm)) (abs_nonneg _)

theorem radius_le (cn:0≤C) (zn:0≤z) (zu:z≤1):radius C z ≤2*C*√z:=by
  have a:z≤√z:=le_sqrt_of_sq_le (by nlinarith)
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left a cn]

theorem fold_price {G X T W L m:ℝ} (gn:0≤G) (xn:0≤X) (tn:0≤T) (wn:0≤W) (co:0≤C)
    (lo:0≤L) (mn:0≤m) (bo:1≤b) (zn:0≤z) (zu:z≤1) (at':|a|≤X*√z):
    G*(W*z)*(b*m)+ (2*(T*radius C z*(b*(L*√z*(b*m))))+
      |a| *(2*(T*radius C z*(b*m)))) ≤
      z*((G*W+4*T*C*(L+X))*(b^2*m)):=by
  have bn:=zero_le_one.trans bo
  have q:=radius_nn co zn
  have u:=radius_le co zn zu
  have a₁:G*(W*z)*(b*m)≤G*(W*z)*(b^2*m):=by gcongr;nlinarith
  have a₂:2*(T*radius C z*(b*(L*√z*(b*m))))≤2*(T*(2*C*√z)*(b*(L*√z*(b*m)))):=by gcongr
  have a₃:|a| *(2*(T*radius C z*(b*m)))≤X*√z*(2*(T*(2*C*√z)*(b^2*m))):=by gcongr;nlinarith
  refine (add_le_add a₁ (add_le_add a₂ a₃)).trans_eq ?_
  linear_combination (4*T*C*(L+X)*b^2*m)*(sq_sqrt zn)

theorem absorb_price {M:ℝ} (mn:0≤M) (an:0≤A) (bo:1≤b) (kk:1≤k)
    (ab:(1+A)*b^2≤U): A*((b^k)^2*M)≤U^k*M:=by
  have a:A≤(1+A)^k:=(le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right an) (Nat.ne_of_gt kk))
  rw [←mul_assoc,←pow_mul,mul_comm k (2:ℕ),pow_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right a (by positivity)) ?_) mn
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) ab _

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
