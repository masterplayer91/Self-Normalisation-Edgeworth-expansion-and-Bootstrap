import SelfNormalized.Section826ChartWidth
import Mathlib.Analysis.Calculus.Deriv.Prod
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

def boxArg (x:Rows n p) (t:ScatterSpace p) (a:ℝ):Entries p×ℝ:=
  (scatterEntry (normalizedRows x),a)+slotMap p t

theorem boxArg_mem (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    {t:ScatterSpace p} (ht:‖t‖≤3*D) {a:ℝ} (ha:a∈Icc η (1-η)):
    boxArg x t a∈chartSet R η (4*D):=by
  obtain ⟨sym,range⟩:=slot_near near ht a
  exact ⟨range,show a+0∈Icc η (1-η) by rwa [add_zero],sym⟩

theorem boxArg_dist (x:Rows n p) (t s:ScatterSpace p) (a b:ℝ):
    ‖boxArg x t a-boxArg x s b‖≤‖t-s‖+|a-b|:=by
  let S:=scatterEntry (normalizedRows x)
  have eq:boxArg x t a-boxArg x s b=slotMap p (t-s)+((S,a)-(S,b)):=by
    unfold boxArg S
    rw [map_sub];abel
  rw [eq]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact ((slotMap p).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (slot_norm p))
  simp [Prod.norm_def,Real.norm_eq_abs]

theorem boxArg_deriv (x:Rows n p) (t:ScatterSpace p) (a:ℝ):
    HasDerivAt (boxArg x t) ((0:Entries p),1) a:=by
  have g:=((hasDerivAt_const a (scatterEntry (normalizedRows x))).prodMk
    (hasDerivAt_id' a)).add_const (slotMap p t)
  exact g

end SelfNormalized.TwoRunBounds.Pop
end
