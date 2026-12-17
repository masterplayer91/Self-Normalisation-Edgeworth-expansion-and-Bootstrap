import SelfNormalized.Section839Bracket
import SelfNormalized.Section839RelativeIncrement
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

open Response (shellEvent shell_meas)
def gain (κ η:ℝ):=2*extent η*Response.incrementCost κ
theorem gain_nn (kp:0<κ)(η:ℝ):0≤gain κ η:=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (extent_one _))) (Response.incrementCost_pos kp).le

theorem local_band [NeZero p] (h:Central P F M κ K η (Response.height η p) s)
    (eq:l=s-1/√(logSize 1 p)) (J:Finset (Fin p)) (xn:0≤a) (tl:l≤t)
    (th:t≤s+1/√(logSize 1 p)) (v:Vec J.card) (vl:∀i,l≤v i)
    (near:∀i,√(logSize 1 p)*|v i-t|≤a):
    let r:=√(logSize 1 p)
    let u:=t+a/r
    let A:=mat F J
    let μ:=fitStd p
    let z:=gain κ η*a*cover (padded F l) Response.weight J
    let E:=cut F J v
    let S:=shellEvent A t
    let B:=shellEvent A u
    |μ.real E-upperIntersection F J t|≤z ∧
      MeasurableSet B ∧ B⊆E ∧ B⊆S ∧ μ.real (E\B)≤z ∧ μ.real (S\B)≤z:=by
  intro r u A μ z E S B
  have ro:1≤r:=by simpa [r] using sqrt_le_sqrt (logSize_ge_one 1 p)
  have rp:=zero_lt_one.trans_le ro
  let t₀:=max l (t-a/r)
  obtain ⟨at',tu,len,be,eg,bs,sg⟩:=bracket F J rp xn tl v vl near
  have la:l≤t₀:=le_max_left _ _
  have wh:=near_height h (eq.symm.le.trans la) (at'.trans th)
  have oo:=one_le_mul_of_one_le_of_one_le (extent_one η) ro
  have e:(Real.log p)≤(extent η*r)^2:=by
    have d:Real.log p ≤ logSize 1 p:=by unfold logSize;rw [Nat.cast_one,log_one];linarith
    rw [mul_pow,show r^2=logSize 1 p from sq_sqrt (zero_le_one.trans (logSize_ge_one _ _))]
    exact d.trans (le_mul_of_one_le_left (zero_le_one.trans (logSize_ge_one _ _))
      (one_le_pow₀ (extent_one _)))
  have inc:=Response.joint_increment h.law h.kp h.up h.fac oo wh e (at'.trans tu) J
  have c:=cover_order la Response.wpos le_rfl F J
  have ip:=Response.incrementCost_pos h.kp
  have l':(u-t₀)*(extent η*r)*Response.incrementCost κ≤gain κ η*a:=by
    change (u-t₀)*r≤2*a at len
    unfold gain
    linarith only [mul_le_mul_of_nonneg_right len
      (mul_nonneg (zero_le_one.trans (extent_one η)) ip.le)]
  have m (y:ℝ):μ.real (shellEvent A y)=upperIntersection F J y:=
    base_mass h.law h.kp h.up h.fac J y
  have b:μ.real (shellEvent A t₀)-μ.real B≤z:=by
    unfold B
    rw [m,m]
    exact inc.trans (mul_le_mul l' c (cover_nn (padded_nn _ _) Response.wpos _)
      (mul_nonneg (gain_nn h.kp _) xn))
  obtain ⟨e₀,e₁,e₂⟩:=sandwich μ (shell_meas A u) be eg bs sg b
  rw [←m]
  exact ⟨e₀,shell_meas A u,be,bs,e₁,e₂⟩
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
