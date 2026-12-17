import SelfNormalized.Section838Contract
import SelfNormalized.Section838Padding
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
open EvenFit.One.Trilinear (tensor)
def price (κ q : ℝ) (r:ℕ) := 20000 * (q*(1+1/κ))^r
def weight := exp 12
theorem wpos: 0 ≤ weight := (exp_pos _).le
theorem price_nn (kp:0<κ) (hq:1≤q) (r:ℕ) : 0≤price κ q r:=by
  have qn:0≤q:=by linarith
  unfold price;positivity

theorem pay_poly (k:ℕ) (u:ℕ) (hu:u≤12):
    (1+(k:ℝ))^u ≤ weight^k := by
  have a:1+(k:ℝ)≤exp k:=by rw [add_comm];exact add_one_le_exp _
  have b:=pow_le_pow_left₀ (by positivity) a u
  refine b.trans ?_
  unfold weight
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (Nat.cast_nonneg _)

variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} (h:Window V E κ q s b μ)
include h

theorem Window.herm : hermCost q b (1/κ) ≤ 700*b^3 := by
  have hq:=h.hq
  have kp:=h.kp
  have qb:=h.qb
  have ib:=h.ib
  have bb:1≤b:=hq.trans qb
  have bn:0≤b:=by linarith
  have sq:b≤b^2:=by nlinarith
  have cb:b^2≤b^3:=by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr bb)]
  unfold hermCost
  refine le_trans (b:=8*b^3+432+3*b*(1+(4*b^2+32))+b*(2*(4*b^2+32)+b)) ?_ ?_
  · gcongr
  · linarith

theorem Window.tensor (i j l:Fin k):
    |EvenFit.One.Trilinear.tensor V s E i j l| ≤ 18900*b^3*μ*(1+(k:ℝ))^6:=by
  apply coeff_bound
  intro u hu
  have hb:0≤b:=le_trans zero_le_one (h.hq.trans h.qb)
  have hp:=h.hp
  have a:=row_bound V h.kp h.en u s h.hq h.tq hb E hp h.hm h.he
  have sn:0≤size u:=Real.sqrt_nonneg _
  refine a.trans (le_trans (b:=700*b^3*μ*(((1+(k:ℝ))*(3*(1+k)))^3)) ?_ (by apply le_of_eq;ring))
  have hh:=h.herm
  have hs:=small_size u hu
  gcongr

theorem Window.triple (σ:Fin p→Fin p→Fin p→ℝ) (hσ:∀i j l, |σ i j l|≤1) (j:Fin k→Fin p)
    (eq:b=cap κ q k) :
    |contract σ (fun u=>∑a,∑d,∑c,EvenFit.One.Trilinear.tensor V s E a d c*(u (j a)*u (j d)*u (j c)))| ≤
      price κ q 3 * (weight^k*μ):=by
  have hp:=h.hp
  have kp:=h.kp
  have qn:0≤q:=zero_le_one.trans h.hq
  have bn:0≤b:=qn.trans h.qb
  have x:=contract_tensor σ hσ j h.tensor
  have le:(k:ℝ)≤1+k:=by linarith
  refine x.trans (le_trans (b:=(1+k)*((1+k)*((1+k)*(20000*b^3*μ*(1+(k:ℝ))^6)))) ?_ ?_)
  · gcongr <;> norm_num
  · rw [eq]
    unfold cap price
    refine le_trans (b:=20000*(q*(1+1/κ))^3*((1+(k:ℝ))^12*μ)) (le_of_eq (by ring)) ?_
    have := pay_poly k 12 le_rfl
    gcongr
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
