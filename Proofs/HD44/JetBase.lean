import HD44.JetGrowth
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

variable {f f' : Vec p → ℝ}

def expSum (r : ℝ) : List (Vec p) → Vec p → ℝ
| [],_ => exp 1
| u::us,x => exp (|dot u x|/r) + expSum r us x

theorem envelope_max (rp : 0 < r) (us : List (Vec p)) (x : Vec p) :
    ∃ t : ℝ, 1 ≤ t ∧ (∀ u ∈ us,|dot u x| ≤ r*t) ∧ exp t ≤ expSum r us x := by
  induction us with
  | nil => exact ⟨1,le_rfl,by simp,le_rfl⟩
  | cons a us ih =>
    obtain ⟨t,lb,ub,e⟩ := ih
    refine ⟨max t (|dot a x|/r),lb.trans (le_max_left _ _),?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|v
      · rw [mul_comm,←div_le_iff₀ rp];exact le_max_right _ _
      · exact (ub u v).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) rp.le)
    · rw [expSum]
      rcases le_total t (|dot a x|/r) with h|h
      · rw [max_eq_right h];exact le_add_of_nonneg_right ((exp_pos _).le.trans e)
      · rw [max_eq_left h];exact le_add_of_nonneg_of_le (exp_pos _).le e

theorem mon_le_pow (us : List (Vec p)) (x : Vec p) (u : 0 ≤ t)
    (v : ∀ g ∈ us, |dot g x| ≤ t) : |mon us x| ≤ t^us.length := by
  induction us with
  | nil => simp [mon]
  | cons a us ih =>
    rw [mon,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (v a (by simp)) (ih fun g hg => v g (by simp [hg])) (abs_nonneg _) u

theorem mon_exp_le (ra : 1 ≤ r) (len : us.length ≤ m) (x : Vec p) :
    |mon us x| ≤ (r^m * m.factorial) * expSum r us x := by
  obtain ⟨t,tl,g,e⟩ := envelope_max (by linarith : 0 < r) us x
  have tr := one_le_mul_of_one_le_of_one_le ra tl
  refine (mon_le_pow us x (zero_le_one.trans tr) g).trans ((pow_le_pow_right₀ tr len).trans ?_)
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (m.factorial:ℝ),←div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
  exact (pow_div_factorial_le_exp t (by linarith) m).trans e

theorem expSum_int (ra : 1 ≤ r) (cn : 0 ≤ C) (s : Safe B us)
    (mass : exp (-(C*r^2))/4 ≤ (freq p).real E) :
    IntegrableOn (expSum r us) E (freq p) ∧
    (∫ x in E,expSum r us x ∂freq p) ≤
      (exp 1 + us.length*(exp (C+2*B)+8))*(freq p).real E := by
  induction us with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    refine ⟨integrable_const _,?_⟩
    simp [expSum,setIntegral_const,mul_comm]
  | cons u us ih =>
    obtain ⟨iu,gu⟩ := relative_exp ra cn (s u (by simp)) mass
    obtain ⟨iv,gv⟩ := ih fun g hg => s g (by simp [hg])
    refine ⟨iu.add iv,?_⟩
    simp only [expSum,List.length_cons,Nat.cast_add,Nat.cast_one,integral_add iu iv]
    linarith

theorem raw_zero (E : Set (Vec p)) (us : List (Vec p)) :
    rawJet E us 0 = ∫ x in E,mon us x ∂freq p := by
  have e (x : Vec p) : dot 0 x = 0 := by simp [dot]
  simp only [rawJet,unscaled,tilted,e,neg_zero,zero_div,exp_zero,mul_one]

def boundJet (m : ℕ) (r C B : ℝ) := r^m * m.factorial * (exp 1 + m*(exp (C+2*B)+8))

theorem raw_origin {U : Set (Vec p)} (sub : E ⊆ U) (ra : 1 ≤ r) (cn : 0 ≤ C) (s : Safe B us) (len : us.length ≤ m)
    (mass : exp (-(C*r^2))/4 ≤ (freq p).real U) :
    |rawJet E us 0| ≤ boundJet m r C B * (freq p).real U := by
  have z : 0 ≤ r := by linarith
  have u : 0 ≤ r^m * m.factorial := by positivity
  obtain ⟨i,v⟩ := expSum_int ra cn s mass
  have e : (∫ x in E,expSum r us x ∂freq p) ≤ ∫ x in U,expSum r us x ∂freq p := by
    apply integral_mono_measure (Measure.restrict_mono_set _ sub) _ i
    exact ae_of_all _ fun x => by
      obtain ⟨t,_,_,b⟩ := envelope_max (by linarith : 0 < r) us x
      exact (exp_pos t).le.trans b
  rw [raw_zero,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i.mono_set sub).const_mul (r^m * m.factorial)) (ae_of_all _ fun x => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs] using mon_exp_le ra len x
  rw [integral_const_mul,boundJet,mul_assoc (r^m * m.factorial)]
  refine mul_le_mul_of_nonneg_left ((e.trans v).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) u
  gcongr

end Counts
end HD44.Six
