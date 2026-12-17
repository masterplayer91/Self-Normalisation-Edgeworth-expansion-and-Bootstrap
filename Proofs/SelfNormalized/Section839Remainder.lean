import SelfNormalized.Section839IntPopRestore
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

open Response (rootCost stretch)
open Base
set_option maxHeartbeats 5500000
/-- The remaining comparison concerns a single intersection under P^n.
There are no resamples in this expression. -/
def jointError [NeZero p] (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ) (s g r:ℝ) (Y:Vec p→ℝ) (J:Finset (Fin p)):ℝ:=
  let X:=Strip.retained (n:=n) (Strip.scaled n g Y) (√(logSize n p)) r s
  |(sample P n).real {x|J⊆X x} -
    (upperIntersection F J s + movedCorrection n P F s g Y J)|

def localRemainder [NeZero p] (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ) (s g r z:ℝ) (Y:Vec p→ℝ):ℝ:=
  let m:=lastIndex (rate n p)
  univ.sup' univ_nonempty (fun J:Finset (Fin p)=>
    if J≠∅ ∧ J.card≤m then jointError P F n s g r Y J / cover (padded F s) z J else 0)

theorem remainder_nn [NeZero p] (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ) (s g r z:ℝ) (Y:Vec p→ℝ):0≤localRemainder P F n s g r z Y:=by
  unfold localRemainder
  dsimp only
  exact le_trans (b:=(if (∅:Finset (Fin p))≠∅ ∧ (∅:Finset (Fin p)).card≤lastIndex (rate n p)
    then jointError P F n s g r Y ∅ / cover (padded F s) z ∅ else 0)) (by simp)
      (le_sup' (fun J:Finset (Fin p)=>if J≠∅ ∧ J.card≤lastIndex (rate n p) then
        jointError P F n s g r Y J / cover (padded F s) z J else 0) (mem_univ ∅))

theorem joint_le [NeZero p] (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ) (s g r:ℝ) (zp:0<z) (Y:Vec p→ℝ)
    (jn:J.Nonempty) (jm:J.card≤lastIndex (rate n p)):
    jointError P F n s g r Y J≤localRemainder P F n s g r z Y*cover (padded F s) z J:=by
  have pp:(0:ℝ)<p:=by exact_mod_cast NeZero.pos p
  have hp:0<joint (padded F s) J:=by
    have he:0<reserve J:=by unfold reserve;positivity
    have a:0≤upperIntersection F J s:=measureReal_nonneg
    exact (add_pos_of_nonneg_of_pos a he).trans_le (padded_joint F s J)
  apply (div_le_iff₀ (mul_pos (pow_pos zp _) hp)).mp
  let f:=fun I:Finset (Fin p)=>if I≠∅ ∧ I.card≤lastIndex (rate n p) then
        jointError P F n s g r Y I / cover (padded F s) z I else 0
  exact le_trans (b:=f J) (by simp only [f,if_pos (And.intro jn.ne_empty jm)];exact le_rfl)
    (le_sup' f (mem_univ J))

def errorCost (K η z:ℝ):=
  2*(genBudget K η 0 (2*max z Response.weight)+exp (1+2*max z Response.weight))

theorem retained_scale {e:ℝ} (rp:0<R):
    Response.retainedCost M κ K η c B z (e/R) r * R=
    Response.retainedCost M κ K η c B z 0 r * R+errorCost K η z*e:=by
  unfold Response.retainedCost Response.localCost Response.populationCost errorCost
  field_simp
  ring
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
