import HD44.Monomial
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

def unscaled (E : Set (Vec p)) (us : List (Vec p)) (z : Vec p) :=
  ∫ x in E, tilted us z x ∂freq p

theorem tilt_at (us : List (Vec p)) (z h x : Vec p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => tilted us (z+s • h) x)
      (tilted (h::us) (z+t • h) x) t := by
  simp only [tilted,dot_add,dot_left,mon]
  have v := (((hasDerivAt_id' t).mul_const (dot h x)).const_add (dot z x)).exp.const_mul (mon us x)
  convert v using 1;ring

theorem tilt_local (us : List (Vec p)) (z h x : Vec p) {t : ℝ}
    (ht : t ∈ Metric.ball (0:ℝ) 1) :
    ‖tilted (h::us) (z+t • h) x‖ ≤ exp (logEnv (h::h::us) x + dot z x) := by
  have u : t * dot h x ≤ |dot h x| := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) ht.le)
  rw [Real.norm_eq_abs,tilted,abs_mul,abs_of_pos (exp_pos _),dot_add,dot_left]
  refine (mul_le_mul_of_nonneg_right (mon_bound _ _) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp];simp only [logEnv];linarith

theorem diff_unscaled (E : Set (Vec p)) (us : List (Vec p)) (z h : Vec p) :
    HasDerivAt (fun t : ℝ => unscaled E us (z+t • h)) (unscaled E (h::us) z) 0 := by
  have v := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t : ℝ => tilted us (z+t • h)) (F':=fun t : ℝ => tilted (h::us) (z+t • h))
    (μ:=(freq p).restrict E) (x₀:=0) zero_lt_one
    (Eventually.of_forall fun t => (tilted_meas _ _).aestronglyMeasurable)
    (tilted_int _ _).integrableOn (tilted_meas _ _).aestronglyMeasurable
    (ae_of_all _ fun x t ht => tilt_local us z h x ht)
    (env_integrable (h::h::us) z).integrableOn
    (ae_of_all _ fun x t _ => tilt_at us z h x t)
  simpa only [unscaled,zero_smul,add_zero] using v.2

def rawJet (E : Set (Vec p)) (us : List (Vec p)) (z : Vec p) :=
  unscaled E us z * exp (-(dot z z)/2)

theorem base_jet (me : MeasurableSet E) (z : Vec p) :
    rawJet E [] z = (freq p).real {x | z+x ∈ E} := by
  rw [rawJet,unscaled,translated_mass z E me,←integral_mul_const]
  simp only [tilted,mon,one_mul,←exp_add,likelihood,neg_div,sub_eq_add_neg]

theorem line_square (z h : Vec p) (t : ℝ) :
    dot (z+t • h) (z+t • h) = dot z z + 2*t*dot h z + t^2*dot h h := by
  rw [dot_add,dot_sym z,dot_add,dot_sym (t • h) (z+t • h),dot_add,dot_sym z (t • h),dot_left,dot_scale]
  ring

theorem diff_factor (z h : Vec p) :
    HasDerivAt (fun t : ℝ => exp (-(dot (z+t • h) (z+t • h))/2))
      (-(dot h z)*exp (-(dot z z)/2)) 0 := by
  simp_rw [line_square]
  have u := (hasDerivAt_id' (0:ℝ))
  have v := (((((u.const_mul 2).mul_const (dot h z)).const_add (dot z z)).add
    ((u.pow 2).mul_const (dot h h))).neg.div_const 2).exp
  convert v using 1;norm_num;ring

theorem diff_rawJet (E : Set (Vec p)) (us : List (Vec p)) (z h : Vec p) :
    HasDerivAt (fun t : ℝ => rawJet E us (z+t • h))
      (rawJet E (h::us) z - dot h z * rawJet E us z) 0 := by
  have v := (diff_unscaled E us z h).mul (diff_factor z h)
  unfold rawJet
  convert v using 1;simp only [zero_smul,add_zero];ring

end Counts
end HD44.Six
