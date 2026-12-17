import HD44.UTiltPrice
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


theorem tilt_cutoff (r : Dsize n p^5 ≤ (n:ℝ)^2) :
    Dsize n p ≤ (HD44.Six.cutoff n p)^4 ∧ √(n:ℝ) ≤ (HD44.Six.cutoff n p)^5 := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have a : Dsize n p ≤ (HD44.Six.cutoff n p)^4 := by
    rw [HD44.Six.cutoff,div_pow,le_div_iff₀ (by positivity)]
    rw [show (√(n:ℝ))^4 = (n:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)]]
    linarith
  refine ⟨a,?_⟩
  rw [pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a cut_pos.le)
  rw [HD44.Six.cutoff,mul_div_cancel₀ _ dx.ne']

theorem tilt_cutoff_tail (r : Dsize n p^5 ≤ (n:ℝ)^2) (x : Vec p) (j : Fin p) :
    |clip n x j - x j| ≤ (1+x j^6)/√(n:ℝ) ∧
    (clip n x j - x j)^2 ≤ (1+x j^6)/Dsize n p := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have z : |x j|^6 = x j^6 := by rw [show 6=2*3 by decide,pow_mul,sq_abs,pow_mul]
  obtain ⟨a,b⟩ := tilt_cutoff r
  rw [le_div_iff₀ (by positivity), le_div_iff₀ dx]
  unfold clip core
  split
  · rename_i h
    have g := cut_pos (n:=n) (p:=p)
    rw [zero_sub,neg_sq,abs_neg]
    constructor
    · have c := b.trans (pow_le_pow_left₀ g.le h.le 5)
      have t := mul_le_mul_of_nonneg_left c (abs_nonneg (x j))
      rw [←pow_succ', z] at t
      linarith
    · have c := a.trans (pow_le_pow_left₀ g.le h.le 4)
      rw [←sq_abs]
      have t := mul_le_mul_of_nonneg_left c (sq_nonneg |x j|)
      rw [←pow_add,z] at t
      linarith
  · simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    constructor <;> positivity

theorem tilt_tail (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ln : 0 ≤ L) (size : (I.card:ℝ) ≤ Dsize n p) (r : Dsize n p^5 ≤ (n:ℝ)^2)
    (x : Vec p) :
    |score n θ x - rawScore n θ x| ≤ (1+|L|)*(Dsize n p/n)*tiltLoad I x ∧
    (score n θ x - rawScore n θ x)^2 ≤ L*(Dsize n p/n)*tiltLoad I x := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have wc : 0 ≤ tiltLoad I x := by unfold tiltLoad; positivity
  have tr : ∑ j ∈ I, θ j ^ 2 ≤ L*((I.card:ℝ)*Dsize n p) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans tp
  have z : score n θ x - rawScore n θ x =
      (∑ j ∈ I,θ j*(clip n x j-x j))/√(n:ℝ) := by
    rw [score,rawScore,←sub_div,←sum_sub_distrib]
    simp only [←mul_sub]
    exact congrArg (fun y => y/√(n:ℝ)) (sum_subset (subset_univ _)
      (fun j _ h => by simp [ht j h])).symm
  rw [z]
  constructor
  · have row (j : Fin p) : |θ j| ≤ (1+|L|)*Dsize n p := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow]
      refine ((single_le_sum (f:=fun j => θ j^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans tp).trans ?_
      exact mul_le_mul (by nlinarith [le_abs_self L,abs_nonneg L,sq_nonneg |L|])
        (by rw [sq];exact mul_le_mul_of_nonneg_right size dx.le) (by positivity) (by positivity)
    rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr np)]
    have t : |∑ j ∈ I,θ j*(clip n x j-x j)| ≤
        ((1+|L|)*Dsize n p) * (tiltLoad I x/√(n:ℝ)) := by
      rw [tiltLoad,sum_div,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_mul (row j) (tilt_cutoff_tail r x j).1 (abs_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right t (by positivity)).trans (le_of_eq ?_)
    rw [←mul_div_assoc,div_div,←sq,Real.sq_sqrt np.le]
    ring
  · rw [div_pow,Real.sq_sqrt np.le]
    have t : ∑ j ∈ I,(clip n x j-x j)^2 ≤ tiltLoad I x/Dsize n p := by
      rw [tiltLoad,sum_div]
      exact sum_le_sum (fun j _ => (tilt_cutoff_tail r x j).2)
    have q := (sum_mul_sq_le_sq_mul_sq I θ (fun j => clip n x j-x j)).trans
      (mul_le_mul tr t (by positivity) (by positivity))
    refine (div_le_div_of_nonneg_right q np.le).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size dx.le) ln)
      (div_nonneg wc dx.le)) np.le).trans (le_of_eq ?_)
    field_simp;ring

end Osc.Retain
end HD44.Six
