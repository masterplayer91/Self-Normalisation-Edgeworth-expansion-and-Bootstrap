import SelfNormalized.Section827PopWave
import SelfNormalized.Section827JetSymbols
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

/-- Gaussian row conditionally on its raw scatter. -/
def mixArm (s t:ℝ):ℂ:=rowNormal s*Complex.exp ((t:ℂ)*Complex.I)
def mixDelta (s t:ℝ):ℂ:=Complex.exp (↑(s+t)*Complex.I)-mixArm s t-(s:ℂ)*Complex.I

def mixture (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  ∫x,mixArm (lin n z x) (quad n z x) ∂(P:Measure (Fin p→ℝ))

def mixCubic (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  ∫x,oddSymbol (lin n z x) (quad n z x)*mixArm (lin n z x) (quad n z x) ∂(P:Measure (Fin p→ℝ))
def mixQuartic (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  ∫x,evenSymbol 1 (lin n z x) (quad n z x)*mixArm (lin n z x) (quad n z x) ∂(P:Measure (Fin p→ℝ))

theorem mixArm_norm (s t:ℝ):‖mixArm s t‖=exp (-s^2/2):=by
  rw [mixArm,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,rowNormal,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem mixArm_le (s t:ℝ):‖mixArm s t‖≤1:=by
  rw [mixArm_norm,Real.exp_le_one_iff];linarith [sq_nonneg s]

theorem mixArm_meas (n:ℕ) (z:RankPlane p):
    Measurable (fun x=>mixArm (lin n z x) (quad n z x)):=by
  have l:=lin_meas n z
  have q:=quad_meas n z
  unfold mixArm rowNormal;fun_prop

#print axioms mixArm_meas
end SelfNormalized.TwoRunBounds.Pop
end
