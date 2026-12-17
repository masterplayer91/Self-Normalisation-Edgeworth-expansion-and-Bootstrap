import HD44.PopRetFrozenTail
import HD44.OrderCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log small_order)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Fin p → Cubic p}
variable {G B A L R t u : ℝ} {d : Cubic p} {j : Fin p}

/-- A remainder bound valid for the entire allowed logarithmic range. -/
theorem untilted_exp {x : ℝ} (hx : |x| ≤ L) :
    exp x ≤ 1+x+(1+exp L)*x^2 := by
  rcases le_total |x| 1 with e|e
  · exact (exp_small e).trans (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (exp_pos _).le)))
  have u := exp_le_exp.mpr ((le_abs_self x).trans hx)
  have w : 1 ≤ x^2 := by simpa only [sq_abs] using one_le_pow₀ (n:=2) e
  nlinarith only [u,le_mul_of_one_le_right (exp_nonneg L) w,sq_nonneg (x+1),w]

/-- On a single row, the linear Taylor term is retained. The third moment
in Scale supplies the second-moment estimate via Cubic.second. -/
theorem untilted_row (sc : d.Scale n P j B) (r : Fin d.count)
    (cap : ∀ x, |t*d.row n r x| ≤ L) :
    (∫ x,exp (t*d.row n r x) ∂(P:Measure (Vec p))) ≤
      exp (t*(∫ x,d.row n r x ∂(P:Measure (Vec p))) +
        (1+exp L)*(t^2*((1+B)*(mu n p ^ 2)^2))) := by
  let Y := fun x => t * d.row n r x
  let μ := (P:Measure (Vec p))
  have m : BD Y := (BD.const t).mul (Cubic.bounded sc r)
  have i : Integrable (fun x => 1+Y x) μ := (integrable_const (1:ℝ)).add (m.int _)
  have r2 : Integrable (fun x => (1+exp L)*Y x^2) μ := (m.sq.int _).const_mul _
  have a := integral_mono (m.ex.int μ) (i.add r2) (fun x => untilted_exp (cap x))
  simp only [Pi.add_apply,integral_add i r2,integral_add (integrable_const _) (m.int μ),
    integral_const,measureReal_univ_eq_one,one_smul] at a
  unfold Y at a
  simp only [mul_pow, integral_const_mul] at a
  refine a.trans (le_trans ?_ (add_one_le_exp _))
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Cubic.second sc r)
    (sq_nonneg t)) (by positivity : 0 ≤ 1+exp L)
  unfold μ
  linarith only [z]

end HD44.Six.Osc.Retain
