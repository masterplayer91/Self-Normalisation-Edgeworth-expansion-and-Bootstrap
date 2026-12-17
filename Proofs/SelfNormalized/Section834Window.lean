import SelfNormalized.Section834Local
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable [NeZero p] {η a b s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

structure Scale (η a f u T e h : ℝ) : Prop where
  eta : 0 < η
  err : 0 < e
  slope : 0 < f
  low : η/2 ≤ a-T-5*e
  high : a-T+5*e ≤ 1-η/2
  width : |a-T-u|+7*e ≤ h/2

theorem Local.to_window (l : Local ν x N s f u T e h) (c : Scale η a f u T e h)
    (V : ℝ) (ev : V = maximum .upper x + (u+T-a)/f) :
    Window (first ν x) (again ν x) η a (maximum .upper x) (a-T) f V s (5*e) (2*e) := by
  have ep := c.err
  have et := c.eta
  have lo := c.low
  have hi := c.high
  have w := c.width
  have b1 : |a-T-5*e-u|+2*e ≤ h/2 := by
    rw [show a-T-5*e-u = a-T-u-5*e by ring]
    have t := abs_sub (a-T-u) (5*e)
    rw [abs_of_pos (by positivity : 0 < 5*e)] at t
    linarith only [t,w]
  have b2 : |a-T+5*e-u|+2*e ≤ h/2 := by
    rw [show a-T+5*e-u = a-T-u+5*e by ring]
    have t := abs_add_le (a-T-u) (5*e)
    rw [abs_of_pos (by positivity : 0 < 5*e)] at t
    linarith only [t,w]
  have a1 := l.outer ep (by linarith : 0 < a-T-5*e) (by linarith) b1
  have a2 := l.outer ep (by linarith : 0 < a-T+5*e) (by linarith) b2
  have hh : h/2 ≤ h := by linarith only [abs_nonneg (a-T-u),ep,w]
  refine ⟨first_mono _ _,again_mono _ _ et,c.slope,lo,hi,by positivity,
    (sub_le_iff_le_add.mp (abs_le.mp a1).2).trans_lt (by linarith only [ep]),
    le_trans (by linarith only [ep]) (le_sub_iff_add_le.mp (abs_le.mp a2).1),?_,?_⟩
  · have z : |a-T-5*e-u-2*e| ≤ h :=
      (abs_sub ..).trans (by rw [abs_of_pos (by positivity : 0 < 2*e)];exact b1.trans hh)
    have d := (abs_le.mp (l.direct _ z)).2
    rw [ev,show maximum .upper x+s-(maximum .upper x+(u+T-a)/f)-(5*e+2*e)/f =
       s+(a-T-5*e-u-2*e)/f by ring]
    exact (sub_le_iff_le_add.mp d).trans_lt (by linarith only [ep])
  · have z : |a-T+5*e-u+2*e| ≤ h :=
      (abs_add_le ..).trans (by rw [abs_of_pos (by positivity : 0 < 2*e)];exact b2.trans hh)
    have d := (abs_le.mp (l.direct _ z)).1
    rw [ev,show maximum .upper x+s-(maximum .upper x+(u+T-a)/f)+(5*e+2*e)/f =
       s+(a-T+5*e-u+2*e)/f by ring]
    exact le_trans (by linarith only [ep]) (le_sub_iff_add_le.mp d)
#print axioms Local.to_window
end OrdinaryWildThreeHalves.Calibration.Endpoints
