import HD44.TaylorFace
import HD44.FTFinite
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

open Window
variable {Y : Rows n p → Rows n p} {F : Faces n p}

def signed (s : ℝ) (j : Fin p) (x : Rows n p) :=
  s * ((∑ i,trim x i j) / √(n:ℝ))
def offset (q s : ℝ) (F : Faces n p) (j : Fin p) (Y : Rows n p → Rows n p) (x : Rows n p) :=
  q*(signed s j (Y x) - F j (Y x))
def tilt (q T s : ℝ) (j : Fin p) (Y : Rows n p → Rows n p) (x : Rows n p) :=
  exp (q*(signed s j (Y x) - q) + (T+3))

def guard (q T : ℝ) (F : Faces n p) (j : Fin p) (x : Rows n p) :=
  max (gap q F j x) (q*(q-F j x)-(T+1))

theorem guard_meas (mf : ∀ j,Measurable (F j)) :
    Measurable (guard q T F j) := by
  have a := gap_meas (q:=q) mf j
  have v := mf j
  unfold guard;fun_prop

theorem signed_m (j : Fin p) (s : ℝ) : Measurable (signed (n:=n) s j) := by
  have m := Winner.trim_meas (n:=n) (p:=p)
  unfold signed;fun_prop

theorem offset_m (my : Measurable Y) (mf : ∀ j,Measurable (F j)) :
    Measurable (offset q s F j Y) :=
  measurable_const.mul (((signed_m j s).comp my).sub ((mf j).comp my))

theorem tilt_bound (my : Measurable Y) (q T s : ℝ) (j : Fin p) :
    BD (tilt q T s j Y) := by
  have m := (signed_m j s).comp my
  let N := (n:ℝ)*HD44.Six.cutoff n p
  refine ⟨(measurable_const.mul (m.sub measurable_const) |>.add measurable_const).exp,
    exp (|q| * (|s| * (N/√(n:ℝ)) + |q|)+(T+3)),(exp_pos _).le,?_⟩
  intro x
  have c : |∑ i,trim (Y x) i j| ≤ N := by
    apply (abs_sum_le_sum_abs _ _).trans
    have g (i : Fin n) : |trim (Y x) i j| ≤ HD44.Six.cutoff n p := by
      unfold trim core;split
      · rw [abs_zero]; exact cut_pos.le
      · exact le_of_not_gt (by assumption)
    simpa [N] using sum_le_sum (s:=univ) (fun i _ => g i)
  have l : |signed s j (Y x)| ≤ |s| * (N/√(n:ℝ)) := by
    rw [signed,abs_mul,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right c (sqrt_nonneg _)) (abs_nonneg _)
  unfold tilt
  rw [abs_of_pos (exp_pos _),exp_le_exp]
  refine add_le_add ?_ le_rfl
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add l (le_refl _))) (abs_nonneg _)

theorem choice_sign (x : Rows n p) (j : Fin p) :
    signed 1 j x = score x j ∨ signed (-1) j x = score x j := by
  unfold signed score
  rcases le_total 0 (∑ i, trim x i j) with h|h
  · left; rw [abs_of_nonneg h,one_mul]
  · right; rw [abs_of_nonpos h,neg_mul,one_mul,neg_div]

end Correction
end HD44.Six
