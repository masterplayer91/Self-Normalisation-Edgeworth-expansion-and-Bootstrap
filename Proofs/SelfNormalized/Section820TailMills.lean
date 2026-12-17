import Theorem43SingleEven

/-! The deterministic Gaussian extreme-value level absorbs the factor p
from the union over possible discarded winners. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 1600000
variable {n p:ℕ} {M κ K U B:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

theorem mills_spike {d F:ℝ} (dn:0≤d) (fn:0≤F):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],
    (lowerEnvelope p d)^2+1≤4*(√(logSize n p))^2 ∧
    ∀S:ℝ,0≤S→(p:ℝ)*(8*exp (-((lowerEnvelope p d)^2/2)+ F*(1+S))) ≤
      C*logSize n p*exp (C*S) := by
  let R:=exp (d/2)*√(d+2)
  let C:=F+16*R*exp F
  have rp:0<R:=by unfold R;positivity
  have cp:0<C:=by unfold C;positivity
  refine ⟨C,cp,?_⟩
  intro n p _ _
  let t:=lowerEnvelope p d
  let D:=logSize n p
  have d1:1≤D:=logSize_ge_one n p
  have dp:=zero_le_one.trans d1
  have lp:log (p:ℝ)≤D:=by unfold D logSize;linarith only [Real.log_natCast_nonneg n]
  have t2:t^2≤2*D:=by
    unfold t lowerEnvelope
    rw [sq_sqrt (zero_le_one.trans (le_max_left ..))]
    apply max_le (by linarith only [d1])
    linarith only [lp,dn,Real.log_nonneg
      (show 1≤1+log (p:ℝ) from le_add_of_nonneg_right (Real.log_natCast_nonneg p))]
  refine ⟨?_,?_⟩
  · rw [sq_sqrt dp]
    change t^2+1≤4*D
    linarith only [d1,t2]
  intro S sn
  have f:=envelope_mills_budget p dn
  have tp:0<t:=f.1
  have tu:t≤2*D:=by nlinarith only [t2,d1,sq_nonneg (t-1)]
  have m:(p:ℝ)*exp (-(t^2)/2) ≤ R*(2*D):=
    ((div_le_iff₀ tp).mp f.2).trans (mul_le_mul_of_nonneg_left tu rp.le)
  have cf:F≤C:=le_add_of_nonneg_right (by positivity)
  have rc:16*R*exp F≤C:=le_add_of_nonneg_left fn
  calc
    _ = ((p:ℝ)*exp (-(t^2)/2))*(8*exp F*exp (F*S)) := by
      change (p:ℝ)*(8*exp (-(t^2/2)+F*(1+S))) = _
      rw [show -(t^2/2)+F*(1+S) = -(t^2)/2+F+F*S by ring,exp_add,exp_add]
      ring
    _ ≤ (R*(2*D))*(8*exp F*exp (F*S)) := mul_le_mul_of_nonneg_right m (by positivity)
    _ = 16*R*exp F*D*exp (F*S) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right rc dp)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right cf sn)) (exp_nonneg _) (mul_nonneg cp.le dp)


end OrdinaryWildThreeHalves.EvenFit.One
end
