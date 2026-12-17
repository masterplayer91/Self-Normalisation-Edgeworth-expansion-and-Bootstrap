import HD44.ProductPerturb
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

open Perturb
open Wild45 (setAt)
variable {i l : Fin n} {y : Vec p × Vec p}

def ampRow (n : ℕ) (j : Fin p) (v : Vec p) := |clip n v j|

def lowWeight (n : ℕ) (T : ℝ) (j : Fin p) (v : Vec p) :=
  ampRow n j v + 2*exp (2*T)

theorem row_bd (n : ℕ) [NeZero n] (j : Fin p) : BD (ampRow n j) := by
  have m := (measurable_pi_apply j).comp (clip_meas (n:=n) (p:=p))
  refine ⟨m.abs,HD44.Six.cutoff n p,cut_pos.le,?_⟩
  intro x;rw [ampRow,abs_abs]; apply cap_core cut_pos.le

theorem amp_mean (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    (∫ x,ampRow n j x ∂(P:Measure (Vec p))) ≤ 2 := by
  have h := var_integrable mom j
  have e := integral_mono ((row_bd n j).int (P:Measure (Vec p)))
    ((integrable_const (1:ℝ)).add h) (by
      intro x
      change |core (HD44.Six.cutoff n p) (x j)| ≤ 1+(x j)^2
      unfold core;split
      · rw [abs_zero];positivity
      nlinarith [sq_nonneg (|x j|-1),sq_abs (x j)])
  rw [integral_add' (integrable_const _) h,integral_const,measureReal_univ_eq_one,one_smul] at e
  simp_rw [sq] at e
  change _ ≤ 1 + correl P j j at e
  linarith only [e,(std j).2]

def part (s t : ℝ) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p)
    (l : Fin n) (v : Vec p) :=
  t*((s/√(n:ℝ))*clip n (plug i k y l v) j)
def waves (s t : ℝ) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p)
    (l : Fin n) (v : Vec p) := wave (part s t j i k y l v)

theorem part_meas (s t : ℝ) (j : Fin p) (i k l : Fin n) (y : Vec p × Vec p) :
    Measurable (part s t j i k y l) :=
  measurable_const.mul (measurable_const.mul
    ((measurable_pi_apply j).comp ((clip_meas (n:=n)).comp (plug_meas i k l y))))

theorem waves_meas (s t : ℝ) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) (l : Fin n) :
    Measurable (waves s t j i k y l) := by
  have e := part_meas s t j i k l y
  unfold waves wave;fun_prop

variable (loc : Location n p q T) (ss : |s|=1)
include loc ss

theorem centered (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (j : Fin p) (i k l : Fin n) (y : Vec p × Vec p) (t : ℝ) (v : Vec p) :
    ‖waves s t j i k y l v - Perturb.expect (tiltedRows P loc ss j i k y) (waves s t j i k y) l‖ ≤
      2*(|t| /√(n:ℝ))*lowWeight n T j v := by
  have z : 0 ≤ 2*(|t| /√(n:ℝ))*lowWeight n T j v := by unfold lowWeight ampRow; positivity
  by_cases u : l=k ∨ l=i
  · have m : ∀ x, waves s t j i k y l x = waves s t j i k y l v := by
      intro x
      rcases u with h|h <;> simp [waves,part,plug,h]
    rw [Perturb.expect,show (waves s t j i k y l) = (fun _ => waves s t j i k y l v) by
      exact funext m,integral_const,measureReal_univ_eq_one,one_smul,sub_self,norm_zero]; exact z
  have k₀ := drift_bd loc ss j i k y l
  have b := tilted_expectation_bound P k₀.1 k₀.2 ((row_bd n j).int _) (fun _ => abs_nonneg _)
  let ν := (tiltedRows P loc ss j i k y l : Measure (Vec p))
  have c : (∫ x, ampRow n j x ∂ν) ≤ 2 * exp (2*T) :=
    b.trans ((mul_le_mul_of_nonneg_left (amp_mean std mom j) (exp_pos _).le).trans_eq (mul_comm _ _))
  have a (x : Vec p) : |part s t j i k y l x| ≤ |t| /√(n:ℝ)*ampRow n j x := by
    simp only [part,plug,if_neg (not_or.mp u).1,if_neg (not_or.mp u).2,abs_mul,abs_div,
      ss,abs_of_nonneg (sqrt_nonneg _),ampRow]
    exact le_of_eq (by ring)
  have v' := osc_center (part_meas s t j i k l y) (((row_bd n j).int ν).const_mul
    (|t| /√(n:ℝ))) a (A:=|t| /√(n:ℝ)*(2*exp (2*T))) (by
      rw [integral_const_mul];exact mul_le_mul_of_nonneg_left c (by positivity)) v
  unfold lowWeight
  exact v'.trans_eq (by ring)

end Osc
end HD44.Six
