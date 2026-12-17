import SelfNormalized.Section839Coverage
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

open Base
def hdRate (n p:ℕ):=logSize n p ^3 / (n:ℝ)
def cutoffRate (M κ K η c:ℝ):=min 1 (Response.tolerance (Response.rootCost M κ K η c) η)
theorem cutoff_pos (ep:0<η) (M κ K c:ℝ) :0<cutoffRate M κ K η c:=
  lt_min one_pos (Response.tol_pos _ ep)

theorem balanced [NeZero n] [NeZero p] (sm:hdRate n p<1):
    ∃k m:ℕ, n=k+m ∧ 0<k ∧ 0<m ∧ k+m≤3*k ∧ k+m≤3*m:=by
  have h:=NeZero.pos n
  have ne:n≠1:=by
    intro e
    have le:1≤logSize n p ^3:=one_le_pow₀ (logSize_ge_one n p)
    unfold hdRate at sm
    rw [e,Nat.cast_one,div_one] at sm
    rw [e] at le
    exact (not_le_of_gt sm) le
  exact ⟨n/2,n-n/2,by omega,by omega,by omega,by omega,by omega⟩

def target (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) [NeZero p]
    (n:ℕ) (η a:ℝ):ℝ:=
  |(sample P n).real {x|wildDouble ν .upper x (2*η) a}-a|

theorem uniformize {δ:ℝ} (dp:0<δ) (ep:0<η) (A:ℝ)
    (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (lo:2*η≤a) (hi:a≤1-2*η)
    (small:hdRate n p<δ → target ν P n η a≤A*hdRate n p):
    target ν P n η a ≤ max A δ⁻¹ * hdRate n p:=by
  have nn:0≤hdRate n p:=div_nonneg (pow_nonneg (zero_le_one.trans (logSize_ge_one n p)) _)
    (Nat.cast_nonneg _)
  rcases lt_or_ge (hdRate n p) δ with h|h
  · exact (small h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) nn)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) nn)
    rw [inv_mul_eq_div]
    apply le_trans _ ((one_le_div dp).mpr h)
    unfold target
    apply abs_le.mpr
    have t:=(show 0≤(sample P n).real {x|wildDouble ν .upper x (2*η) a} by exact measureReal_nonneg)
    have t':=(show (sample P n).real {x|wildDouble ν .upper x (2*η) a}≤1 by
      exact (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one)
    constructor <;> linarith
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
