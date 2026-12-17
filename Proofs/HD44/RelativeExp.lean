import HD44.Orthant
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

/-- Pointwise split of the exponential at the natural moderate-deviation scale. -/
theorem split_exp (ra : 1 ≤ r) (cn : 0 ≤ C) (dn : 0 ≤ d) (db : d ≤ B) (a : ℝ) :
    exp (a/r) ≤ exp (C + 2*B) + exp (-(C*r^2)) * exp (2*r*a-2*r^2*d) := by
  have rp : 0 < r := by linarith
  rcases le_total (a/r) (C+2*B) with h|h
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr h) (by positivity)
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  rw [←exp_add,exp_le_exp]
  have h' : C+2*d ≤ a/r := by linarith
  have z : r^2*(a/r) = r*a := by field_simp;ring
  nlinarith only [z,mul_le_mul_of_nonneg_left h' (sq_nonneg r),
    mul_nonneg (show 0 ≤ r^2-1 by nlinarith) (show 0 ≤ a/r by linarith)]

def doubleLike (r : ℝ) (h x : Vec p) :=
  likelihood ((2*r) • h) x + likelihood ((-2*r) • h) x

theorem dl_int (r : ℝ) (h : Vec p) : Integrable (doubleLike r h) (freq p) ∧
    (∫ x,doubleLike r h x ∂freq p) = 2 := by
  unfold doubleLike;exact ⟨(like_int _).add (like_int _),by
    rw [integral_add (like_int _) (like_int _),total_likelihood,total_likelihood];norm_num⟩

theorem dominate (ra : 1 ≤ r) (cn : 0 ≤ C) (hb : dot h h ≤ B) (x : Vec p) :
    exp (|dot h x|/r) ≤ exp (C+2*B) + exp (-(C*r^2)) * doubleLike r h x := by
  refine (split_exp ra cn (dot_nn h) hb _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
  unfold doubleLike likelihood
  rw [dot_left,dot_scale,dot_left,dot_scale]
  rcases le_total 0 (dot h x) with u|u
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [abs_of_nonneg u];exact le_of_eq (by congr 1;ring)
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [abs_of_nonpos u];exact le_of_eq (by congr 1;ring)

theorem dot_meas (h : Vec p) : Measurable fun x => dot h x := by unfold dot;fun_prop

theorem relative_exp (ra : 1 ≤ r) (cn : 0 ≤ C) (hb : dot h h ≤ B)
    (mass : exp (-(C*r^2))/4 ≤ (freq p).real E) :
    IntegrableOn (fun x => exp (|dot h x|/r)) E (freq p) ∧
    (∫ x in E,exp (|dot h x|/r) ∂freq p) ≤ (exp (C+2*B)+8)*(freq p).real E := by
  have i := (dl_int r h).1
  have s := (integrable_const (μ:=(freq p).restrict E) (exp (C+2*B))).add
    (i.integrableOn.const_mul (exp (-(C*r^2))))
  have w := dominate ra cn hb
  have u : IntegrableOn (fun x => exp (|dot h x|/r)) E (freq p) := by
    refine s.mono' (((dot_meas h).abs.div_const r).exp.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using w x
  refine ⟨u,(integral_mono u s w).trans ?_⟩
  have g : (∫ x in E,doubleLike r h x ∂freq p) ≤ 2 := by
    apply le_trans _ (dl_int r h).2.le
    apply integral_mono_measure Measure.restrict_le_self _ i
    exact ae_of_all _ fun x => add_nonneg (exp_pos _).le (exp_pos _).le
  rw [integral_add' (integrable_const _) (i.integrableOn.const_mul _),integral_const_mul,
    setIntegral_const,smul_eq_mul]
  linarith only [mass,mul_le_mul_of_nonneg_left g (exp_pos (-(C*r^2))).le]

end Counts
end HD44.Six
