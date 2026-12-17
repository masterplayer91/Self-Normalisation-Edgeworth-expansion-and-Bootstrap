import SelfNormalized.Section839Columns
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

def Paid (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (y:Rows n p)
    (s β:ℝ) (ν:ProbabilityMeasure ℝ) (D C b:ℝ) :=
  D^2 * ∑i,rowPay P F y s β ν i^2 ≤ C*b

theorem free (cn:0≤C) (bn:0≤b):Paid P F y s 0 ν D C b:=by
  simpa [Paid,rowPay] using mul_nonneg cn bn

theorem paid [NeZero n] (wt:boundedWeights ν B) (bo:1≤B)
    (dd:1≤D) (hn:0≤H) (lp:0<l) (ld:l≤D)
    (ow:∀j,tensorWeight (responseWeights n P F s l) j≤ω j)
    (small:bill (D^3/n) H (D^3/(n:ℝ)^2) ω x ≤ b) (tiny:16*b≤1)
    (aa:(β*responseScale n P F s l)^2*l≤A) (bn:0≤b) (M:ℝ):
    Paid P F x s β ν D (constants B M A) b:=by
  let w:=responseWeights n P F s l
  let α:=β*responseScale n P F s l
  have bp:=zero_lt_one.trans_le bo
  have an:0≤A:=(mul_nonneg (sq_nonneg _) lp.le).trans aa
  have mark:=marks w (B:=B) dd hn ow small tiny lp.le ld aa
  have bd (i:Fin n):rowPay P F x s β ν i^2 ≤ (1+B^4)^2*markRadius w B l α x i^2:=by
    rw [←mul_pow,←sq_abs (rowPay ..)]
    have e:=effective_match lp β s x P F i
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [rowPay,mul_add,←mul_assoc β (cubicResponse ..),e.1,e.2]
    apply (abs_add_le _ _).trans
    rw [abs_mul _ (fourth ν)]
    unfold markRadius
    rw [mul_add]
    apply add_le_add
    · exact (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith : 1≤B^2+1)).trans
        (le_mul_of_one_le_left (by positivity) (by nlinarith [show 0≤B^4 by positivity]))
    · rw [mul_comm (1+B^4),mul_assoc _ (B^3+1) (1+B^4)]
      exact mul_le_mul_of_nonneg_left ((fourth_cap wt).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left
          (by positivity) (le_add_of_nonneg_left (by positivity : 0≤B^3))))) (abs_nonneg _)
  have sm:=sum_le_sum (s:=univ) (fun i _=>bd i)
  rw [←mul_sum] at sm
  unfold Paid
  apply (mul_le_mul_of_nonneg_left sm (sq_nonneg D)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left mark (sq_nonneg _)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (constants_bound B M an).2.2.2.2 bn
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
