import HD44.LowRow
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

def sensitive (j : Fin p) (T : ℝ) (f : Rows n p → ℝ) (l : Fin n) (x : Rows n p) :=
  lowWeight n T j (x l) * |f x - f (setAt l x 0)|

def Influence (ν : Measure (Rows n p)) (j : Fin p) (T B : ℝ) (f : Rows n p → ℝ) :=
  ∀ l, Integrable (sensitive j T f l) ν ∧
    (∫ x, sensitive j T f l x ∂ν) ≤ B * mu n p / √(n:ℝ)

def losses (i k : Fin n) (c t : ℝ) (l : Fin n) :=
  if l=k ∨ l=i then 0 else c*(t^2/n)
def vary (f : Rows n p → ℝ) (t : ℝ) (x : Rows n p) := wave (-(t*f x))

theorem loss_range (rs : goalRate n p ≤ 1) (cn : 0 ≤ c) (cu : c ≤ 1)
    (h : |t| ≤ Dsize n p) : c*(t^2/n) ≤ 1 ∧ t^2/n ≤ 1 := by
  have d := size_lb (n:=n) (p:=p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [goalRate,div_le_iff₀ (by positivity),one_mul] at rs
  have b := (pow_le_pow_right₀ d (by decide : 4 ≤ 6)).trans rs
  have y : Dsize n p ^2 ≤ n := by nlinarith [sq_nonneg (Dsize n p ^2)]
  have wt : t^2/n ≤ 1 := by
    rw [div_le_iff₀ np,one_mul,←sq_abs t]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans y
  exact ⟨mul_le_one₀ cu (by positivity) wt,wt⟩

theorem sum_loss (i k : Fin n) (cn : 0 ≤ c) (t : ℝ) :
    c*t^2-2*(c*(t^2/n)) ≤ ∑ l,losses i k c t l := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let d := c*(t^2/n)
  have dn : 0 ≤ d := by unfold d;positivity
  have b (l : Fin n) : d - (if l=k then d else 0) - (if l=i then d else 0) ≤
      losses i k c t l := by
    change _ ≤ if l=k ∨ l=i then 0 else d
    by_cases a : l=k <;> by_cases r : l=i <;> simp [a,r] <;> split <;> linarith
  have h := sum_le_sum (s:=univ) fun l _ => b l
  simp only [sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have e : (n:ℝ)*d = c*t^2 := by unfold d;field_simp
  change c*t^2-2*d ≤ _
  linarith

theorem linear_decay (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M 1 T b ρ)
    (ss : |s|=1) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q))
    (h : |t| ≤ Dsize n p) (l : Fin n) :
    ‖Perturb.expect (tiltedRows P loc ss j i k y) (waves s t j i k y) l‖ ≤
      exp (-(losses i k (speed b ρ T) t l)) := by
  have a := (speed_pos T bp ru).le
  have v := (loss_range loc.small a (min_le_left _ _) h).2
  by_cases r : l=k ∨ l=i
  · rw [losses,if_pos r,neg_zero,exp_zero]
    apply char_le _ (part s t j i k y l)
  have ac : mass n (combine n j s 0) ≤ 1 := by
    simpa using combined_mass (j:=j) (n:=n) (α:=0) (H:=0) (by simp [mass]) ss
  have en := combined_signal (n:=n) (α:=0) (j:=j) rfl ss
  have z := free_gap loc ss mn zero_le_one bp ru law small ac en lo hi j i k y l
  rw [min_eq_right v] at z
  have e : part s t j i k y l = testPhase n (combine n j s 0) t := by
    funext v
    rw [part,plug,if_neg (not_or.mp r).1,if_neg (not_or.mp r).2,testPhase,poly_combined]
    simp [poly]
  rw [losses,if_neg r]
  change ‖phi _ (part s t j i k y l)‖ ≤ _
  rw [e]
  apply z.trans;apply exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (le_trans (min_le_right _ _) (by linarith [loss_pos T bp ru] : lossRate b ρ T/8 ≤ lossRate b ρ T))
    (by positivity))

theorem oscillation (f : Rows n p → ℝ) (t : ℝ) (x y : Rows n p) :
    ‖vary f t x - vary f t y‖ ≤ 2*|t| *|f x - f y| := by
  unfold vary
  apply (wave_diff _ _).trans
  rw [←neg_mul,←neg_mul,←mul_sub,abs_mul,abs_neg,mul_assoc]

end Osc
end HD44.Six
