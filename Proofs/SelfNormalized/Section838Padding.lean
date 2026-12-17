import SelfNormalized.Section838Moments
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
def cap (κ q : ℝ) (k : ℕ) := q*(1+1/κ)*(1+k)
structure Window (V:Fin k → Vec p) (E:Set (Vec p)) (κ q s b μ : ℝ) : Prop where
  kp : 0 < κ
  hq : 1 ≤ q
  tq : |s| ≤ q
  qb : q ≤ b
  ib : 1/κ ≤ b
  hp : 0 < μ
  hm : (fitStd p).real E ≤ μ
  he : q^2*(1/κ)/2-q*b ≤ log μ
  en : ∀ j,OrdinaryWildThreeHalves.energy (V j) ≤ 1/κ

theorem window [NeZero p] (law : dataClass P M κ U) (kp:0<κ) (up:0<U)
    (fac:∀i j,(∑a,F i a*F j a)=correl P i j)
    (hq:1≤q) (sq:|s|≤q) (lg:log p≤q^2) (J:Finset (Fin p)) :
    Window (fitDual P (coreIndex J) (fun i => F (coreIndex J i)))
      (fitFactor (fun i => F (coreIndex J i)) ⁻¹' orthant (flatCut s))
      κ q s (cap κ q J.card) (joint (padded F s) J) := by
  have pp : (0:ℝ)<p:=by exact_mod_cast NeZero.pos p
  have pr : 0<reserve J := by unfold reserve;positivity
  have pad := padded_joint F s J
  rw [←base_mass law kp up fac] at pad
  have re := le_trans (le_add_of_nonneg_left measureReal_nonneg) pad
  have kn := Nat.cast_nonneg (α:=ℝ) J.card
  have qn:0≤q:=by linarith
  have kk:0≤1/κ:=by positivity
  have lo:1/κ ≤ 1+1/κ:=by linarith
  have qb:q ≤ cap κ q J.card:=by
    unfold cap
    calc q = q*1*1 := by ring
         _ ≤ _ := by gcongr <;> linarith
  have ib:1/κ ≤ cap κ q J.card:=by
    unfold cap
    calc 1/κ = 1*(1/κ)*1 := by ring
         _ ≤ _ := by gcongr <;> linarith
  refine ⟨kp,hq,sq,qb,ib,pr.trans_le re,(le_add_of_nonneg_right pr.le).trans pad,?_,?_⟩
  · refine (le_trans ?_ (Real.log_le_log pr re))
    unfold reserve cap
    rw [Real.log_pow,Real.log_div one_ne_zero pp.ne',Real.log_one]
    linarith only [mul_le_mul_of_nonneg_left lg kn,sq_nonneg q,
      mul_nonneg (sq_nonneg q) kk,mul_nonneg (mul_nonneg (sq_nonneg q) kk) kn]
  · exact fit_dual_energy law kp up _ _ (fun i j => fac _ _)

theorem partial_bound (m : ℕ) {w : Finset (Fin p) → ℝ} (hw:∀J,0≤w J) (zn:0≤z)
    {f:Finset (Fin p)→ℝ} (cn:0≤c) (h:∀J,|f J|≤c*cover w z J):
    |affinePartial f m| ≤ c * generating w z := by
  have lv := levels_cover hw zn univ m
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left lv cn))
  rw [mul_sum]
  refine (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ m))
    (fun i _ _ => mul_nonneg cn (sum_nonneg fun J _ => cover_nn hw zn J))))
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold affineLayer layer
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun J _ => h J)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
