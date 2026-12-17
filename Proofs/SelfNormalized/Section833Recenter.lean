import SelfNormalized.Section833Center
import SelfNormalized.Section833Forms
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


namespace Forms
variable (F : Forms ι α)
def translate (m : α) : Forms ι α :=
  ⟨F.a,F.b,fun j v => F.x j v - F.x j m,fun j v => F.y j v - F.y j m,
    fun j v => F.z j v - F.z j m,F.am,F.bm⟩

def meanCost (m : α) :=
  ∑ j, |F.b j| * (F.x j m^2 + F.y j m^2 + F.z j m^2)

omit [MeasurableSpace α] in
theorem shifted (m v : α) :
    (F.translate m).envelope v ≤ 8*(F.envelope v + F.envelope m) := by
  unfold envelope
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  simp only [translate]
  rw [←mul_add,mul_left_comm (8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [four_shift (F.x j v) (F.x j m),four_shift (F.y j v) (F.y j m),
    four_shift (F.z j v) (F.z j m)]

omit [MeasurableSpace α] in
theorem centered_cube (m v : α) (d : ℝ) :
    |d*((F.translate m).cube v-F.cube v)| ≤
      F.meanCost m + 16*d^2*(F.envelope v + F.envelope m) := by
  unfold cube applySum meanCost envelope
  rw [←sum_sub_distrib,mul_sum,←sum_add_distrib,mul_sum,←sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  simp only [translate]
  rw [←mul_sub,mul_left_comm d,abs_mul,←mul_add,mul_left_comm (16*d^2)]
  refine (mul_le_mul_of_nonneg_left (cubic_cost _ _ _ _ _ _ _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity))

#print axioms centered_cube
end Forms

end OrdinaryWildThreeHalves.Calibration
