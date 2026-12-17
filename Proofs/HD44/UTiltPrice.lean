import HD44.PopRetSetup
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}


open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log log_dim_room small_order scale_sq)


def tiltCharge (L : ℝ) := 2*(1+|L|)+8*|L|+32*|L|^2
def tiltPrice (M K L : ℝ) := 8*|K| * |L| + tiltCharge L*(1+|M|)
def tiltLimit (L : ℝ) := (exp (-(2+64*|L|)))^4

theorem tiltPrice_nn (M K L : ℝ) : 0 ≤ tiltPrice M K L := by
  unfold tiltPrice tiltCharge
  positivity

theorem tiltLimit_pos (L : ℝ) : 0 < tiltLimit L := by
  unfold tiltLimit
  positivity

def tiltLoad (I : Finset (Fin p)) (x : Vec p) := ∑ j ∈ I, (1+x j^6)
def rawScore (n : ℕ) (θ x : Vec p) := (∑ j, θ j * x j)/√(n:ℝ)

theorem tilt_small (ht : On θ I) (hi : I.card ≤ order n p)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    (I.card:ℝ) ≤ Dsize n p ∧ (I.card:ℝ)*eps n p ≤ 2 ∧
    Dsize n p^5 ≤ (n:ℝ)^2 ∧ ∀ x, 2*|score n θ x| ≤ logInv n p := by
  unfold tiltLimit at rs
  have g := cutoff_log rs
  have e : 2 ≤ logInv n p := by linarith [abs_nonneg L]
  obtain ⟨_,k,d,u⟩ := small_order e hi
  have r := add_one_le_exp (logInv n p)
  rw [logInv,Real.exp_neg,Real.exp_log eps_pos] at r
  have ep := eps_pos (n:=n) (p:=p)
  have pay := mul_le_mul_of_nonneg_right r ep.le
  rw [inv_mul_cancel₀ ep.ne'] at pay
  have f := mul_le_mul_of_nonneg_right k ep.le
  have dx := (log_dim_room (n:=n) (p:=p)).2
  refine ⟨d,?_,?_,?_⟩
  · unfold logInv at f
    linarith only [f,pay,ep]
  · have z := pow_le_one₀ ep.le u (n:=4)
    rw [rate_eq,goalRate,div_le_iff₀ (by positivity),one_mul] at z
    exact (pow_le_pow_right₀ size_lb (show 5 ≤ 6 by decide)).trans z
  · have t : On ((2:ℝ) • θ) I := fun j h => by simp [ht j h]
    have w : ∑ j, ((2:ℝ) • θ) j^2 ≤ 4*L*((I.card:ℝ)*Dsize n p) := by
      simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]
      linarith
    intro x
    have z := score_bound t w (by positivity) (by linarith [le_abs_self L]) e k x
    rw [show score n ((2:ℝ) • θ) x = 2 * score n θ x by
      simp only [score,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum];ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at z
    exact z

theorem tilt_fourth_coeff (size : (I.card:ℝ) ≤ Dsize n p) (kε : (I.card:ℝ)*eps n p ≤ 2) :
    exp (logInv n p)*(L*((I.card:ℝ)*Dsize n p)/n)^2*I.card ≤ 2*L^2*(Dsize n p/n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ep := eps_pos (n:=n) (p:=p)
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have a : (I.card:ℝ)^2 * ((I.card:ℝ)*eps n p) ≤ Dsize n p^2*2 :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2) kε (by positivity) (by positivity)
  rw [logInv,Real.exp_neg,Real.exp_log ep]
  calc
    _ = L^2 * (Dsize n p/n) * ((I.card:ℝ)^2 * ((I.card:ℝ)*eps n p) / Dsize n p^2) := by
      field_simp
      ring_nf
      nlinarith only [congrArg (fun z : ℝ => z * L^2 * I.card^3 * Dsize n p * n) (scale_sq (n:=n) (p:=p))]
    _ ≤ L^2 * (Dsize n p/n) * 2 := by
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (by linarith)) (by positivity)
    _ = _ := by ring

theorem tilt_fourth (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ln : 0 ≤ L) (size : (I.card:ℝ) ≤ Dsize n p) (kε : (I.card:ℝ)*eps n p ≤ 2)
    (x : Vec p) :
    exp (logInv n p)*(score n θ x)^4 ≤ 2*L^2*(Dsize n p/n)*tiltLoad I x := by
  have a := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => x j^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←pow_mul] at a
  have h : (∑ j ∈ I,x j^2)^2 ≤ (I.card:ℝ)*tiltLoad I x :=
    a.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => scale_four (x j))) (by positivity))
  have y := pow_le_pow_left₀ (sq_nonneg _) (project_score ht tp ln x) 2
  rw [←pow_mul,mul_pow] at y
  have w := y.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left w (exp_pos _).le).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (tilt_fourth_coeff size kε) (by unfold tiltLoad; positivity)

end Osc.Retain
end HD44.Six
