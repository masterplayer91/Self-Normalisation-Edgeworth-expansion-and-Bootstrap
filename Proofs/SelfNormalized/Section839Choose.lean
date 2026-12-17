import SelfNormalized.Section839Scale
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

open Response (tolerance tol_pos)
theorem tol_sqrt {Z:ℝ} (ep:0<η) (bn:0≤b) (sm:b≤tolerance Z η) :
    Z*√b≤η:=by
  apply le_of_sq_le_sq _ ep.le
  rw [mul_pow,sq_sqrt bn]
  have t:=(le_div_iff₀ (by positivity:0<1+Z^2)).mp sm
  linarith only [t,bn]

theorem select_limit (ep:0<η) (lb:1≤L) (c X Q:ℝ):
    ∃δ:ℝ,0<δ ∧ δ≤singletonLimit L ∧
      ∀b:ℝ,0≤b → b<δ → 16*b≤1 ∧ Q*√b≤1 ∧ X*√b≤η ∧ c*X*√b≤1/2:=by
  let t₁:=tolerance Q 1
  let t₂:=tolerance X η
  let t₃:=tolerance (c*X) (1/2)
  let δ:=min (singletonLimit L) (min (1/16) (min t₁ (min t₂ t₃)))
  have ls:0<singletonLimit L:=by
    have lp:=zero_lt_one.trans_le lb
    unfold singletonLimit schedule;positivity
  have t1:0<t₁:=tol_pos _ one_pos
  have t2:0<t₂:=tol_pos _ ep
  have t3:0<t₃:=tol_pos _ (by norm_num)
  refine ⟨δ,by unfold δ;positivity,min_le_left _ _,?_⟩
  intro b bn bd
  have v:=bd.le.trans (min_le_right _ _)
  obtain ⟨sm,q,z,e⟩:=(show b≤1/16 ∧ b≤t₁ ∧ b≤t₂ ∧ b≤t₃ by simpa only [le_min_iff] using v)
  exact ⟨by linarith only [sm],tol_sqrt one_pos bn q,tol_sqrt ep bn z,tol_sqrt (by norm_num) bn e⟩

theorem charge_bounds {V:ℝ} (ln:0≤L) (vn:0≤V) (qn:0≤q) (B K η U:ℝ) (sn:0≤s) (su:s≤A):
    0<recenterPrice K η 1 L U V (q+s*translationCost B) ∧
    recenterPrice K η 1 L U V (q+s*translationCost B) ≤
     recenterPrice K η 1 L U V (q+A*translationCost B):=by
  have tn:0≤translationCost B:=by unfold translationCost centerCoef fourthFactor;positivity
  have sm:0≤summationCost K η 1 L U:=by unfold summationCost paddedCost genBudget;positivity
  unfold recenterPrice
  exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right su tn]⟩

theorem cover_budget [NeZero n] [NeZero p] (mn:0≤M) (R₁ C E:ℝ)
    :
    (6*M+M)*((R₁^2*logSize 1 p)^2/n)+C*(logSize n p^3/n)+E*(logSize n p^3/n)
    ≤ ((6*M+M)*R₁^4+C+E)*(logSize n p^3/n):=by
  have l:=Response.log_mono n p
  have d:=logSize_ge_one n p
  have u:logSize 1 p^2≤logSize n p^3:=
    (pow_le_pow_left₀ (zero_le_one.trans (logSize_ge_one _ _)) l 2).trans
      (pow_le_pow_right₀ d (by decide))
  have e:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) n))
    (show 0≤(6*M+M)*R₁^4 by positivity)
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
