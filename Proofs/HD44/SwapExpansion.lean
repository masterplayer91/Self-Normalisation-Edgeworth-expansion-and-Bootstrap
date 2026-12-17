import HD44.AcceptedGap
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

/-- Expansion in an independent copy y of the active rows. The coefficient
array may vary with the base sample x. There is no input about the
characteristic function of the mixed sample. -/
structure Split (G : Fin n → Set (Vec p)) (x : Rows n p)
    (f : Rows n p → ℝ) (H U : ℝ) where
  const : ℝ
  coeff : Fin n → Index p → ℝ
  ac : ∀ i ∈ active G x, mass n (coeff i) ≤ H
  line : ∀ i ∈ active G x, signal n (coeff i)
  count : ℕ
  err : Fin count → Rows n p → ℝ
  size : Fin count → ℝ
  rows : Fin count → Finset (Fin n)
  rank : ∀ i, (rows i).card ≤ 3
  uses : ∀ i l, l ∉ rows i → ∀ y z, err i (Wild45.setAt l y z) = err i y
  meas : ∀ i, Measurable (err i)
  cap : ∀ i y, |err i y| ≤ size i
  pos : ∀ i, 0 ≤ size i
  price : ∑ i,size i ≤ U
  eq : ∀ y, f (mix G x y) = const +
    (∑ l ∈ active G x, poly (coeff l) (clip n (mix G x y l))) + ∑ i,err i y

variable {f : Rows n p → ℝ} {U : ℝ}

def one (e : Split G x f H U) (t : ℝ) (l : Fin n) (y : Vec p) : ℂ :=
  wave (if l ∈ active G x then testPhase n (e.coeff l) t (draw (G l) (x l) y) else 0)
def many (e : Split G x f H U) (t : ℝ) (i : Fin e.count) (y : Rows n p) : ℂ :=
  ((t * e.err i y : ℝ) : ℂ) * Complex.I

theorem identity (e : Split G x f H U) (t : ℝ) (y : Rows n p) :
    wave (t*f (mix G x y)) = HD44.Six.integrand (one e t) (many e t) univ
      (fun _ => wave (t*e.const)) y := by
  have h : (∏ i,one e t i (y i)) =
      wave (t * ∑ l ∈ active G x, poly (e.coeff l) (clip n (mix G x y l))) := by
    unfold one wave testPhase
    rw [←Complex.exp_sum,←sum_mul,←Complex.ofReal_sum,←sum_filter,
      filter_mem_eq_inter,univ_inter,mul_sum]
    rfl
  unfold HD44.Six.integrand
  rw [h,e.eq]
  unfold many wave
  rw [←sum_mul,←Complex.ofReal_sum,←mul_sum,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast;ring

theorem one_m (mg : ∀ l, MeasurableSet (G l)) (e : Split G x f H U) (t : ℝ)
    (l : Fin n) : Measurable (one e t l) := by
  unfold one
  by_cases h : l ∈ active G x
  · have w : Measurable (fun y => draw (G l) (x l) y) :=
      (draw_m (mg l)).comp ((measurable_const (a:=x l)).prodMk measurable_id)
    have z := (poly_meas (e.coeff l)).comp ((clip_meas (n:=n)).comp w)
    simp only [one,h,if_true,testPhase,wave]
    exact (Complex.continuous_exp.measurable.comp
      (Measurable.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul z)) measurable_const))
  simp only [one,h,if_false]
  exact measurable_const

theorem many_m (e : Split G x f H U) (t : ℝ) (i : Fin e.count) :
    Measurable (many e t i) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (e.meas i))).mul measurable_const

theorem many_b (e : Split G x f H U) (t : ℝ) (i : Fin e.count) (y : Rows n p) :
    ‖many e t i y‖ ≤ |t| * e.size i := by
  rw [many,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (e.cap _ _) (abs_nonneg _)
end Osc
end HD44.Six
