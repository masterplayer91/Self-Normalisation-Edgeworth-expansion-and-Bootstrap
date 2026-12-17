import SelfNormalized.Section839Split
import SelfNormalized.Section839Layers
import SelfNormalized.Section839Pay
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

open Response (price_nn fac_one height wpos)
def amp (κ η : ℝ):=Response.price κ (Response.factor η) 3 +
    Response.price κ (Response.factor η) 2 + Response.price κ (Response.factor η) 2
theorem amp_nn (kp:0<κ) (η:ℝ):0≤amp κ η:=
  add_nonneg (add_nonneg (Response.price_nn kp (fac_one η) 3) (Response.price_nn kp (fac_one η) 2))
    (Response.price_nn kp (fac_one η) 2)

theorem signed_bound [NeZero n] [NeZero p] (h:Central P F M κ K η (height η p) s)
    (col:Columns P y D C d) (pe:Paid P F y s β ν D C b)
    (bs:∀i,b≤d i) (bp:0<b) (ld:logSize 1 p≤D)
    (ls:l≤s) (wu:Response.weight≤U) (J:Finset (Fin p)):
    |signedCorrection P F y s β ν J| ≤
      amp κ η * radius C (∑i∈J,d i) * cover (padded F l) U J:=by
  have e:=zero_lt_one.trans_le col.co
  by_cases je:J=∅
  · subst J
    rw [signed_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (amp_nn h.kp _) (radius_nn e.le
      (sum_nonneg fun i _=>col.dn i))) (cover_nn (padded_nn _ _) (wpos.trans wu) _)
  have hn:=nonempty_iff_ne_empty.mpr je
  have le:=subset_fee bs col.dn hn
  have pp:=bp.trans_le le
  have rp:0<radius C (∑i∈J,d i):=by unfold radius;positivity
  have w:=Response.window h.law h.kp h.up h.fac h.hq h.sq h.lg J
  let u:=coreIndex J
  let W:=fun i j l=>∑a,c3 y (u i) (u j) (u l) a
  let v:=fun j=>∑i,centeredDesign id y i (u j)*rowPay P F y s β ν i
  have g:=local_coord (J:=J) col
  have hu (i j r): (√(logSize 1 p))^3 * |W i j r| ≤radius C (∑i∈J,d i) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ld) 3)
      (abs_nonneg _)).trans (col.cubic (g i) (g j) (g r))
  have hv (i): logSize 1 p*|v i|≤radius C (∑i∈J,d i):=by
    apply (mul_le_mul_of_nonneg_right ld (abs_nonneg _)).trans
    exact col.mixed (g i) (rowPay P F y s β ν) (le_trans pe (mul_le_mul_of_nonneg_left le e.le))
  have hd(i j):logSize 1 p*|extract u (gramDiff P y) i j| ≤radius C (∑i∈J,d i):=
    (mul_le_mul_of_nonneg_right ld (abs_nonneg _)).trans (col.gram (g i) (g j))
  obtain ⟨a₁,a₂,a₃⟩:=scaled_layers w rp W v _ hu hv hd
  rw [split_signed h hn]
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add a₁ a₃)) a₂) ?_)
  unfold amp
  simp only [add_mul]
  simp only [←add_mul]
  exact mul_le_mul_of_nonneg_left (cover_order ls wpos wu F J)
    (mul_nonneg (amp_nn h.kp η) rp.le)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
