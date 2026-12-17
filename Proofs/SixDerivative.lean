import TensorSieve
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Real
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Directions belonging to different rows are kept in their own tensor slots.
The derivative budget is for the normalized chart, evaluated at the current point. -/
theorem mixed_six_comp (g:F→ℝ)(p:E→F)(hg:ContDiff ℝ 6 g)(hp:ContDiff ℝ 6 p)
    (x u v:E){C B:ℝ} (hgB:∀i≤6, ‖iteratedFDeriv ℝ i g (p x)‖≤C)
    (hpB:∀ i : ℕ, (1 ≤ i) → (i ≤ 6) → ‖iteratedFDeriv ℝ i p x‖≤B^i):
    |iteratedFDeriv ℝ 6 (g ∘ p) x ![u,u,u,v,v,v]| ≤
       (720*C*B^6)*(‖u‖^3*‖v‖^3) :=by
  let d:=iteratedFDeriv ℝ 6 (g ∘ p) x
  have h:=d.le_opNorm ![u,u,u,v,v,v]
  have hd:‖d‖ ≤ 720*C*B^6:=by
    simpa [d,Nat.factorial] using norm_iteratedFDeriv_comp_le hg hp (n:=6) (by decide) x hgB hpB
  have prod: (∏i:Fin 6, ‖(![u,u,u,v,v,v]:Fin 6→E) i‖)=‖u‖^3*‖v‖^3:=by
    simp [Fin.prod_univ_succ];ring
  rw [←Real.norm_eq_abs];rw [prod] at h
  exact h.trans (mul_le_mul_of_nonneg_right hd (by positivity))
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.mixed_six_comp
