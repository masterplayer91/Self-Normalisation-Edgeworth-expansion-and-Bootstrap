import SelfNormalized.Section838Charge
import SelfNormalized.Section838Slope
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

theorem double_price (kp:0<κ) (hq:1≤q) {μ:ℝ} (hp:0<μ) (k:ℕ):
    let b := cap κ q k
    k*(k*(73*b^2*μ))+k*(37*b^2*μ) ≤ price κ q 2 * (weight^k*μ):= by
  have qn:0≤q:=zero_le_one.trans hq
  have a:=pay_poly k 4 (by decide)
  dsimp only [cap,price]
  refine le_trans (b:=20000*(q*(1+1/κ))^2*((1+(k:ℝ))^4*μ)) ?_ (by gcongr)
  have u : (k:ℝ)≤1+k:=by linarith
  have v: (1:ℝ)≤1+k:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  let x:=(q*(1+1/κ)*(1+k))^2*μ
  have xn:0≤x:=by unfold x;positivity
  have hi: (k:ℝ)*(k*(73*x))+k*(37*x)≤
      (1+k)*((1+k)*(73*x))+(1+k)*((1+k)*(37*x)):=by
    have d: 37*x ≤ (1+(k:ℝ))*(37*x) := le_mul_of_one_le_left (by positivity) v
    exact add_le_add (by gcongr) (mul_le_mul u d (by positivity) (by positivity))
  have hv:=mul_le_mul_of_nonneg_right (by norm_num : (110:ℝ)≤20000)
    (show 0≤(q*(1+1/κ))^2*((1+(k:ℝ))^4*μ) by positivity)
  unfold x at hi
  linarith only [hi,hv]

def amount (U η : ℝ) := genBudget U η 0 weight + exp (1+weight)
structure Central (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (M κ U η q s:ℝ) : Prop where
  law : dataClass P M κ U
  kp : 0 < κ
  up : 0 < U
  fac : ∀i j,(∑a,F i a*F j a)=correl P i j
  ep : 0 < η
  eu : η < 1
  lower : η ≤ gaussianMaxCDF F s
  upper : gaussianMaxCDF F s ≤ 1-η
  hq : 1 ≤ q
  sq : |s| ≤ q
  lg : log p ≤ q^2

variable [NeZero p] (h:Central P F M κ U η q s)
include h
theorem Central.total (m:ℕ) (d:ℕ) {f:Finset (Fin p)→ℝ}
    (ff:∀J,|f J| ≤ price κ q d * cover (padded F s) weight J):
    |affinePartial f m| ≤ price κ q d * amount U η := by
  have nn := price_nn h.kp h.hq d
  refine (partial_bound m (padded_nn F s) wpos nn ff).trans (mul_le_mul_of_nonneg_left ?_ nn)
  exact padded_budget wpos (lower_count h.law h.fac h.up h.ep h.eu (le_refl 0) h.lower h.upper
    (by rw [sub_self,zero_div]) le_rfl wpos)

theorem Central.gram (n:ℕ) (v:Table p) (hv:∀i j, |v i j|≤1):
    |gramResponse n P F s v| ≤ price κ q 2 * amount U η:=by
  have e : gramResponse n P F s v =
     affinePartial (fun J=>gramLayer P F s J v) (truncOrder (rate n p)):=by
    simp only [gramResponse,affinePartial,affineLayer,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
  rw [e]
  apply h.total
  intro J
  unfold gramLayer
  split
  · simp only [LinearMap.zero_apply,abs_zero]
    exact mul_nonneg (price_nn h.kp h.hq _) (cover_nn (padded_nn _ _) wpos _)
  · have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
    exact (w.slope (extract (coreIndex J) v) (fun i j=>hv _ _)).trans
      (double_price h.kp h.hq w.hp J.card)

theorem Central.lin (n:ℕ) (v:Vec p) (hv:∀i, |v i|≤1):
    |linearResponse n P F s v| ≤ price κ q 2 * amount U η:=by
  apply h.total
  intro J
  have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
  refine (w.leg_abs (fun i=>v (coreIndex J i)) (fun i=>hv _)).trans
    (le_trans (le_add_of_nonneg_right ?_) (double_price h.kp h.hq w.hp J.card))
  have:=w.hp
  positivity

theorem Central.cube (n:ℕ) (σ:Fin p→Fin p→Fin p→ℝ) (hσ:∀i j l,|σ i j l|≤1):
    |contract σ (rowFunction n P F s)| ≤ price κ q 3 * amount U η:=by
  rw [contract_row]
  apply h.total
  intro J
  by_cases j:J=∅
  · have e : rowTerm P F s J = 0 := by funext u;simp [rowTerm,j]
    rw [e,map_zero,abs_zero]
    exact mul_nonneg (price_nn h.kp h.hq _) (cover_nn (padded_nn _ _) wpos _)
  · have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
    unfold rowTerm
    simp only [if_neg j]
    exact w.triple σ hσ (coreIndex J) rfl
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
