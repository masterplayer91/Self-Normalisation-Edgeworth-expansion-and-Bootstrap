import HD44.UTiltMean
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


/-- The squared population tilt and its normalizing constant cost at most
an exponential in the number of selected coordinates times the log scale. -/
theorem tilt_bounds (law : Laws P M κ K b ρ) (ht : On θ I) (_ne : I.Nonempty)
    (hi : I.card ≤ order n p)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    (∫ x,exp (2*score n θ x) ∂(P : Measure (Vec p))) ^ n ≤
      exp (tiltPrice M K L * I.card * Dsize n p) ∧
    exp (-(tiltPrice M K L * I.card * Dsize n p)) ≤
      (Z (P:Measure (Vec p)) (score n θ)) ^ n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨u,v⟩ := tilt_one_row law ht hi tp ln rs
  have a := pow_le_pow_left₀ (integral_nonneg (fun _ => exp_nonneg _)) u n
  have g := pow_le_pow_left₀ (exp_nonneg _) v n
  rw [←Real.exp_nat_mul,mul_div_cancel₀ _ np.ne'] at a
  rw [←Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ np.ne'] at g
  exact ⟨a,g⟩

theorem tilt_upper (law : Laws P M κ K b ρ) (ht : On θ I) (ne : I.Nonempty)
    (hi : I.card ≤ order n p)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    (Z (P:Measure (Vec p)) (score n θ)) ^ n ≤
      exp (tiltPrice M K L * I.card * Dsize n p) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  let c := tiltPrice M K L * I.card * Dsize n p / n
  have cn : 0 ≤ c := div_nonneg
    (mul_nonneg (mul_nonneg (tiltPrice_nn _ _ _) kp.le) dx.le) np.le
  have u := (tilt_one_row law ht hi tp ln rs).1
  have w (x : Vec p) : exp (score n θ x) ≤ 1/2*(1+exp (2*score n θ x)) := by
    rw [two_mul,exp_add]
    linarith only [sq_nonneg (exp (score n θ x)-1)]
  have i := tilt_double_int P ht hi tp ln rs
  have h : Z (P:Measure (Vec p)) (score n θ) ≤
      ∫ x, 1/2*(1+exp (2*score n θ x)) ∂(P:Measure (Vec p)) :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => exp_nonneg _)
      (((integrable_const _).add i).const_mul _) (ae_of_all _ w)
  rw [integral_const_mul,integral_add (integrable_const _) i,integral_const,
    measureReal_univ_eq_one,one_smul] at h
  have a : Z (P:Measure (Vec p)) (score n θ) ≤ exp c := by
    change _ ≤ exp c at u
    linarith only [h,u,Real.one_le_exp cn]
  have g := pow_le_pow_left₀ (show 0 ≤ Z (P:Measure (Vec p)) (score n θ)
    from integral_nonneg (fun _ => exp_nonneg _)) a n
  rw [←Real.exp_nat_mul, show (n:ℝ)*c = tiltPrice M K L * I.card * Dsize n p by
    unfold c;rw [mul_div_cancel₀ _ np.ne']] at g
  exact g

end Osc.Retain
end HD44.Six
