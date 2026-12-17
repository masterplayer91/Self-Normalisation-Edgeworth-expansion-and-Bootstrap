import MixR28Regular
import EndpointShield
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/-! A smooth horizontal clamp for conditional distributions. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix ContDiff

variable {p : ℕ} {κ K : ℝ}

def clamp (s : ℕ) (x : ℝ) := x * smoothTransition (((s:ℝ)+1)^2 - x^2)
def cap (s : ℕ) (u : State p) : State p :=
  (fun j => clamp s (u.1 j), u.2)

theorem clamp_smooth (s : ℕ) : ContDiff ℝ ∞ (clamp s) :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

theorem clamp_eq (s : ℕ) (x : ℝ) (hx : |x| ≤ (s:ℝ)) : clamp s x = x := by
  rw [clamp,smoothTransition.one_of_one_le, mul_one]
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  linarith [Nat.cast_nonneg (α:=ℝ) s]

theorem clamp_off (s : ℕ) (x : ℝ) (hx : (s:ℝ)+1 ≤ |x|) : clamp s x = 0 := by
  rw [clamp,smoothTransition.zero_of_nonpos, mul_zero]
  have h := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at h
  linarith

theorem cap_meas (s : ℕ) : Measurable (cap (p:=p) s) :=
  Measurable.prodMk (measurable_pi_lambda _ fun j =>
    (clamp_smooth s).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_fst))
    measurable_snd

theorem cap_eq (s : ℕ) (u : State p) (hu : ‖u‖ ≤ (s:ℝ)) : cap s u = u := by
  refine Prod.ext (funext fun j => clamp_eq s _ ?_) rfl
  exact ((norm_le_pi_norm u.1 j).trans (norm_fst_le u)).trans hu

end SelfNormalized.FixedEndpoint.Mixed
