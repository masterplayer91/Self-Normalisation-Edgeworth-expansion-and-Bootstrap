import SelfNormalized.Section838Calibration
import SelfNormalized.Section838StripRate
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
open Strip (densityScale)
def densityCost (U η:ℝ):=
  exp (((2:ℝ)^U-1)*(-log η))/normalTailConstant*(1+factor η)
def lowCount (U η:ℝ):=exp (((2:ℝ)^U-1)*(-log η))/normalTail 3

theorem dim_lower (p:ℕ): √(logSize 1 p) ≤ densityScale p := by
  have z:=Real.log_natCast_nonneg p
  have a:=sq_sqrt (show 0≤2*log p by positivity)
  unfold logSize densityScale
  rw [Nat.cast_one,log_one,sqrt_le_iff]
  exact ⟨by positivity,by linarith only [a,z,sqrt_nonneg (2*log p)]⟩

variable [NeZero p] (h:Central P F M κ U η (height η p) s)
include h
theorem Central.discount :
    (p:ℝ)*exp (-s^2/2) ≤ densityCost U η*densityScale p:=by
  have l:1≤√(logSize 1 p):=by simpa using sqrt_le_sqrt (logSize_ge_one 1 p)
  have b:=central_exponential_price P F h.law h.fac h.up h.ep h.lower
  have cap:=h.sq
  have pn:=normalTailConstant_pos
  have a:1+|s|≤(1+factor η)*densityScale p:=by
    have z:=dim_lower p
    rw [add_mul,one_mul]
    exact add_le_add (l.trans z) (cap.trans (mul_le_mul_of_nonneg_left z
      (zero_le_one.trans (fac_one η))))
  unfold densityCost
  rw [mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left a (by positivity))

theorem Central.low_count (hs:s≤3) : (p:ℝ)≤lowCount U η:=by
  have i:normalTail 3≤normalTail s:=measureReal_mono (Set.Ioi_subset_Ioi hs)
  have pn:=normalTailConstant_pos
  have w:0<normalTail 3:=(lt_of_lt_of_le (by positivity)
    (normal_tail_lower (by norm_num : (0:ℝ)≤3)))
  exact (le_div_iff₀ w).mpr ((mul_le_mul_of_nonneg_left i (Nat.cast_nonneg _)).trans
    (central_gaussian_tail_budget P F h.law h.fac h.up h.ep h.lower))

theorem Central.profile_cost {A X:ℝ} {f:Fin p→ℝ} (an:0≤A) (xn:0≤X) (le:∀j,f j≤X):
    A*exp (-s^2/2)*(∑j,f j)/densityScale p≤A*densityCost U η*X:=by
  have g:=sum_le_sum (s:=univ) fun j _=>le j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  rw [div_le_iff₀ (show 0<densityScale p by unfold densityScale;positivity)]
  refine (mul_le_mul_of_nonneg_left g (by positivity:0≤A*exp (-s^2/2))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.discount (mul_nonneg an xn)]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
