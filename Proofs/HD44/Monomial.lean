import HD44.RelativeExp
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

def mon : List (Vec p) → Vec p → ℝ
| [],_ => 1
| u::us,x => dot u x * mon us x

def logEnv : List (Vec p) → Vec p → ℝ
| [],_ => 0
| u::us,x => |dot u x| + logEnv us x

theorem dot_add (u v x : Vec p) : dot (u+v) x = dot u x + dot v x := by
  simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_sub (u v x : Vec p) : dot (u-v) x = dot u x - dot v x := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
theorem dot_sym (u v : Vec p) : dot u v = dot v u := by
  simp only [dot];apply sum_congr rfl;intros;ring

theorem logEnv_meas (us : List (Vec p)) : Measurable (logEnv us) := by
  induction us with
  | nil => exact measurable_const
  | cons h u ih => exact (dot_meas h).abs.add ih

theorem mon_meas (us : List (Vec p)) : Measurable (mon us) := by
  induction us with
  | nil => exact measurable_const
  | cons h u ih => exact (dot_meas h).mul ih

theorem mon_bound (us : List (Vec p)) (x : Vec p) :
    |mon us x| ≤ exp (logEnv us x) := by
  induction us with
  | nil => simp [mon,logEnv]
  | cons h u ih =>
    rw [mon,logEnv,abs_mul,exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp |dot h x|]) ih (abs_nonneg _) (exp_pos _).le

theorem env_integrable (us : List (Vec p)) (z : Vec p) :
    Integrable (fun x => exp (logEnv us x + dot z x)) (freq p) := by
  induction us generalizing z with
  | nil => simpa [logEnv] using (mgf_int 1 z).1
  | cons h u ih =>
    refine ((ih (z+h)).add (ih (z-h))).mono'
      (((logEnv_meas _).add (dot_meas _)).exp.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _),Pi.add_apply,logEnv,dot_add,dot_sub]
    rcases le_total 0 (dot h x) with w|w
    · apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [abs_of_nonneg w];apply le_of_eq;congr 1;ring
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [abs_of_nonpos w];apply le_of_eq;congr 1;ring

def tilted (us : List (Vec p)) (z x : Vec p) := mon us x * exp (dot z x)

theorem tilted_meas (us : List (Vec p)) (z : Vec p) : Measurable (tilted us z) :=
  (mon_meas us).mul (dot_meas z).exp

theorem tilted_int (us : List (Vec p)) (z : Vec p) :
    Integrable (tilted us z) (freq p) := by
  refine (env_integrable us z).mono' (tilted_meas _ _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,tilted,abs_mul,abs_of_pos (exp_pos _),exp_add]
  exact mul_le_mul_of_nonneg_right (mon_bound _ _) (exp_pos _).le

end Counts
end HD44.Six
