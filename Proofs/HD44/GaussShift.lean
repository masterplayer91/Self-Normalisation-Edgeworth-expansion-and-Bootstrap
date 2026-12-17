import HD44.GaussLift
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

theorem total_likelihood (h : Vec p) :
    ∫ x,likelihood h x ∂freq p = 1 := by
  simpa using (translated_mass h Set.univ MeasurableSet.univ).symm

theorem like_int (h : Vec p) : Integrable (likelihood h) (freq p) :=
  by
    by_contra u
    have z := integral_undef u
    rw [total_likelihood] at z;norm_num at z

theorem dot_nn (h : Vec p) : 0 ≤ dot h h := sum_nonneg fun _ _ => mul_self_nonneg _
theorem dot_scale (a b : ℝ) (g h : Vec p) :
    dot (a • g) (b • h) = a*b*dot g h := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intros;ring
theorem dot_left (a : ℝ) (g h : Vec p) : dot (a • g) h = a*dot g h := by
  simpa using dot_scale a 1 g h

theorem mgf_int (a : ℝ) (h : Vec p) :
    Integrable (fun x => exp (a*dot h x)) (freq p) ∧
    (∫ x,exp (a*dot h x) ∂freq p) = exp (a^2*dot h h/2) := by
  have eq : (fun x => exp (a*dot h x)) =
      fun x => exp (a^2*dot h h/2) * likelihood (a • h) x := by
    funext x;rw [likelihood,dot_scale,dot_left,←exp_add];congr 1;ring
  rw [eq]
  exact ⟨(like_int _).const_mul _,by rw [integral_const_mul,total_likelihood,mul_one]⟩

theorem twice (h g : Vec p) :
    likelihood h g ^2 = exp (dot h h) * likelihood ((2:ℝ) • h) g := by
  rw [likelihood,likelihood,dot_left,dot_scale,←exp_add,←exp_nat_mul]
  congr 1;push_cast;ring

theorem shift_lower (me : MeasurableSet E) (h : Vec p)
    (u : 1/2 ≤ (freq p).real {g | h+g ∈ E}) :
    exp (-(dot h h))/4 ≤ (freq p).real E := by
  rw [translated_mass h E me] at u
  have g (x : Vec p) : likelihood h x ≤ exp (dot h h) + likelihood ((2:ℝ) • h) x / 4 := by
    apply le_of_mul_le_mul_left _ (exp_pos (dot h h))
    linarith only [twice h x,sq_nonneg (2*exp (dot h h) - likelihood h x)]
  have y := integral_mono (μ:=(freq p).restrict E) (like_int h).integrableOn
    ((integrable_const (exp (dot h h))).add ((like_int ((2:ℝ) • h)).integrableOn.div_const 4)) g
  rw [integral_add' (integrable_const _) ((like_int _).integrableOn.div_const _),
    setIntegral_const,smul_eq_mul,integral_div,←translated_mass ((2:ℝ) • h) E me] at y
  rw [exp_neg,←one_div,div_right_comm,div_le_iff₀ (exp_pos _)]
  linarith only [u,y,measureReal_le_one (μ:=freq p) (s:={g | (2:ℝ) • h+g ∈ E})]

end Counts
end HD44.Six
