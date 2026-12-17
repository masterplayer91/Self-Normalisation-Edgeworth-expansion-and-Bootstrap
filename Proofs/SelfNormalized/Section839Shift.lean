import SelfNormalized.Section839FreezeDef
import SelfNormalized.Section839Bracket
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

def dual (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (J:Finset (Fin p)):=fitDual P (ordered J) (mat F J)

theorem shifted_bound [NeZero p] (h:Central P F M κ K η (Response.height η p) s)
    (hj:J.Nonempty) (v:Vec J.card) (t:ℝ) (y:Rows n p) (β:ℝ) (ν:ProbabilityMeasure ℝ):
    let r:=rem P F (ordered J) y s β ν (dual P F J)
    let E:=cut F J v
    let S:=shellEvent (mat F J) s
    |approximation P F (ordered J) y t s β ν (mat F J) v - frozen P F y s β t ν J| ≤
      |(fitStd p).real E-upperIntersection F J t| + |r t E-r s S|:=by
  intro r E S
  have e:r t E=approximation P F (ordered J) y t s β ν (mat F J) v-(fitStd p).real E:=rfl
  have a:r s S=approximation P F (ordered J) y s s β ν (mat F J) (flatCut s)-
      (fitStd p).real S:=rfl
  have m:(fitStd p).real S=upperIntersection F J s:=base_mass h.law h.kp h.up h.fac J s
  rw [e,a,m]
  unfold mat
  rw [frozen_shift hj]
  unfold frozen
  refine le_trans (le_of_eq ?_) (abs_add_le ..)
  congr 1
  ring

theorem near_scale {r W X:ℝ} (zn:0≤z) (zu:z≤1) (bz:b≤z)
    (wn:0≤W) (xn:0≤X) (ro:1≤r)
    (near:|t-s| * r≤X*√b) (v:Vec k) (tv:∀i,r*|v i-t|≤W*z):
    |t-s|≤X*√z ∧ ∀i,r*|v i-s|≤(W+X)*√z:=by
  have rn:=zero_le_one.trans ro
  have x:=near.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt bz) xn)
  refine ⟨(le_mul_of_one_le_right (abs_nonneg _) ro).trans x,?_⟩
  intro i
  rw [add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ t _) rn).trans ?_
  rw [mul_add,mul_comm r |t-s|]
  exact add_le_add ((tv i).trans (mul_le_mul_of_nonneg_left
    (le_sqrt_of_sq_le (by nlinarith)) wn)) x

theorem cover_floor [NeZero n] [NeZero p] (J:Finset (Fin p)) (l:ℝ)
    (F:Matrix (Fin p) (Fin p) ℝ) (qo:1≤q) (lo:logSize n p^3/n≤z):
    (1/(p:ℝ))^J.card/(n:ℝ)≤(q*√z)*cover (padded F l) Response.weight J:=by
  have a:1≤Response.weight:=one_le_exp_iff.mpr (by norm_num)
  apply (split_floor J l F qo lo).trans
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (joint_nn (padded_nn _ _) _) (one_le_pow₀ a))
    (mul_nonneg (zero_le_one.trans qo) (sqrt_nonneg _))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
