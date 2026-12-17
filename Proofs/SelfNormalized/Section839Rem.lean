import SelfNormalized.Section839Affine
import SelfNormalized.Section839Slab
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

def layerCost (κ q:ℝ):=Response.price κ q 3+Response.price κ q 2+Response.price κ q 2
theorem layer_nn (kp:0<κ) (qo:1≤q):0≤layerCost κ q:=
  add_nonneg (add_nonneg (Response.price_nn kp qo 3) (Response.price_nn kp qo 2))
    (Response.price_nn kp qo 2)

theorem rem_bound [NeZero n] [NeZero p] (kp:0<κ)
    (en:∀j,OrdinaryWildThreeHalves.energy (V j)≤1/κ)
    (col:Columns P y D C d) (pe:Paid P F y s β ν D C b) (ed:D=logSize n p)
    (bz:b≤z) (zp:0<z) (ji:∀i,d (I i)≤z)
    (qo:1≤q) (hi:|t|≤q*√D)
    (mp:(1/(p:ℝ))^k/(n:ℝ)≤μ) (hm:(fitStd p).real E≤μ):
    |rem P F I y s β ν V t E|≤layerCost κ q *radius C z*(Response.weight^k*μ):=by
  have w:=short_window kp en col.dd ed qo hi mp hm
  have e:=zero_lt_one.trans_le col.co
  have rp:0<radius C z:=by unfold radius;positivity
  let W:=fun i j l=>∑a,c3 y (I i) (I j) (I l) a
  let v:=fun j=>∑i,centeredDesign id y i (I j)*rowPay P F y s β ν i
  have hu (i j r): (√D)^3 * |W i j r| ≤radius C z :=col.cubic (ji i) (ji j) (ji r)
  have hv (i):D*|v i|≤radius C z:=
    col.mixed (ji i) (rowPay P F y s β ν) (le_trans pe (mul_le_mul_of_nonneg_left bz e.le))
  have hd(i j):D*|extract I (gramDiff P y) i j| ≤radius C z:=col.gram (ji i) (ji j)
  obtain ⟨a₁,a₂,a₃⟩:=scaled_D col.dd w rp W v _ hu hv hd
  rw [rem_split,layerCost]
  exact (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add a₁ a₃)) a₂) (le_of_eq (by ring)))

theorem rem_sub [NeZero p] {A E:Set (Vec p)} (am:MeasurableSet A)
    (ea:A⊆E) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (I:Fin k ↪ Fin p) (y:Rows n p) (s β:ℝ) (ν:ProbabilityMeasure ℝ)
    (V:Fin k→Vec p) (t:ℝ):
    rem P F I y s β ν V t E-rem P F I y s β ν V t A =
      rem P F I y s β ν V t (E\A):=by
  have int:Integrable (density P F I y t s β ν V) (fitStd p):=
    (density_mem P F I y t s β ν V).integrable (by norm_num)
  unfold rem
  rw [integral_diff am int.integrableOn ea,measureReal_diff ea am]
  ring

theorem subset_slabs [NeZero p] {A S E:Set (Vec p)} (am:MeasurableSet A)
    (ea:A⊆E) (sa:A⊆S) (em:(fitStd p).real (E\A)≤μ)
    (ss:(fitStd p).real (S\A)≤μ)
    (learn:∀D:Set (Vec p),(fitStd p).real D≤μ → |rem P F I y s β ν V t D|≤H):
    |rem P F I y s β ν V t E-rem P F I y s β ν V t S|≤2*H:=by
  refine (abs_sub_le _ (rem P F I y s β ν V t A) _).trans ?_
  rw [abs_sub_comm _ (rem P F I y s β ν V t S),rem_sub am ea,rem_sub am sa,two_mul]
  exact add_le_add (learn _ em) (learn _ ss)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
