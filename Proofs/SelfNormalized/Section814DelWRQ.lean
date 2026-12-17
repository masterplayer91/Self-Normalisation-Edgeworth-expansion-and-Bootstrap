/-
  Deletion width `delW`, extra deletions `XDfun` and the linear term as row-quadratic widths,
  under a uniform-in-good-weights column tail bound `ColTailEnv` (for unmarked columns a tilted
  Chernoff bound; for marked columns the self-normalized large-deviation envelope of [10]).
-/
import SelfNormalized.Section814ILGood

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Uniform column tail of the double resample on good outer weights. -/
def ColTailEnv (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s₀ : ℝ) (bad : Set (Vec n))
    (q : Fin p → ℝ) : Prop :=
  ∀ w ∉ bad, ∀ d, (sample ν n).real {w' | s₀ < column (resample (resample x w) w') d} ≤ q d

theorem delW_le_rq (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c₀ s₀ : ℝ) {bad : Set (Vec n)}
    {q : Fin p → ℝ} (hT : ColTailEnv ν x s₀ bad q) (hq : ∀ d, 0 ≤ q d) (hh : 0 < cutH n p)
    {w : Vec n} (hw : w ∉ bad) : delW ν x c₀ s₀ w ≤ (delSumRQ x c₀ q).eval w := by
  classical
  rw [delSumRQ_eval x c₀ q hq]
  unfold delW
  refine sum_le_sum fun d _ => ?_
  have h1 := omitted_resample_le x c₀ d w hh
  have hi : (omittedColumn c₀ d).indicator (fun _ => (1 : ℝ)) (resample x w) =
      if resample x w ∈ omittedColumn c₀ d then 1 else 0 := by
    rw [Set.indicator_apply]
  rw [hi]
  have hP := hT w hw d
  have hP0 : 0 ≤ (sample ν n).real {w' | s₀ < column (resample (resample x w) w') d} :=
    measureReal_nonneg
  have hI0 : 0 ≤ (if resample x w ∈ omittedColumn c₀ d then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  calc _ ≤ (if resample x w ∈ omittedColumn c₀ d then (1 : ℝ) else 0) * q d :=
        mul_le_mul_of_nonneg_left hP hI0
    _ ≤ (delRQ x c₀ d).eval w * q d := mul_le_mul_of_nonneg_right h1 (hq d)
    _ = _ := mul_comm _ _

theorem XDfun_le_env (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c₁ s : ℝ) {bad : Set (Vec n)}
    {q : Fin p → ℝ} (hT : ColTailEnv ν x s bad q) {w : Vec n} (hw : w ∉ bad) :
    XDfun ν c₁ x s w ≤ ∑ d, (omittedColumn c₁ d).indicator (fun _ => (1 : ℝ)) x * q d := by
  unfold XDfun
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hT w hw d)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Row function of the lift sum `liftSum 0 β`. -/
def lsRow (β : Vec n) (i : Fin n) (y : ℝ) : ℝ := β i * (y ^ 2 - 1)

theorem liftSum_zero_rows (β w : Vec n) : liftSum 0 β w = ∑ i, lsRow β i (w i) := by
  unfold liftSum lsRow; simp

theorem lin_le_rq (hn : 0 < n) (h₀ : ℝ) (β : Vec n) {ε : ℝ} (hε : 0 < ε) (w : Vec n) :
    |h₀ + liftSum 0 β w| ≤ (RQ.const |h₀|).eval w + (absRQ (lsRow β) ε).eval w := by
  rw [RQ.eval_const hn, liftSum_zero_rows]
  have := absRQ_le hn (lsRow β) hε w
  have := abs_add h₀ (∑ i, lsRow β i (w i))
  linarith

theorem absRQ_lsRow_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (β : Vec n) {ε : ℝ} (hε : 0 < ε) : (absRQ (lsRow β) ε).Good ν :=
  absRQ_good weights _ (fun i => by unfold lsRow; fun_prop) hε

end Section811
end OrdinaryWildThreeHalves
