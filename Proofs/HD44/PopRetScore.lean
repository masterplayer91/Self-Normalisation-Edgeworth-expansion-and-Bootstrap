import HD44.PopRetGate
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

def score (n : ℕ) (θ x : Vec p) := (∑ j, θ j * clip n x j)/√(n:ℝ)
theorem score_meas (n : ℕ) [NeZero n] (θ : Vec p) : Measurable (score n θ) := by
  unfold score
  exact (Finset.measurable_sum _ (fun j _ => measurable_const.mul
    ((measurable_pi_apply j).comp clip_meas))).div_const _

theorem score_sq (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (x : Vec p) :
    (score n θ x)^2 ≤ (L*((I.card:ℝ)*Dsize n p))/n * (∑ j ∈ I,clip n x j^2) := by
  have a : ∑ j ∈ I,θ j*clip n x j = ∑ j,θ j*clip n x j := by
    apply sum_subset (subset_univ _)
    intro j _ h
    simp [ht j h]
  have b : ∑ j ∈ I,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans tp
  rw [score,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),←a,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq I θ (clip n x)).trans
    (mul_le_mul_of_nonneg_right b (by positivity))

theorem project_score (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ln : 0 ≤ L) (x : Vec p) :
    (score n θ x)^2 ≤ (L*((I.card:ℝ)*Dsize n p))/n * (∑ j ∈ I,x j^2) := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  refine (score_sq ht tp x).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro j _
  unfold clip core
  split <;> simp [sq_nonneg]

theorem unit_cost (ln : 0 ≤ L) (size : (I.card:ℝ) ≤ Dsize n p) :
    L*((I.card:ℝ)*Dsize n p)/n * I.card ≤ L*eps n p^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [div_mul_eq_mul_div,div_le_iff₀ np,mul_assoc L (eps n p ^ 2),Uniform.Cubic.scale_sq]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2)
    (show 0 ≤ L*Dsize n p by positivity)]

theorem score_gate (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ln : 0 ≤ L) (size : (I.card:ℝ) ≤ Dsize n p) (jp : 0 < J)
    (cut : L*J*eps n p^2 ≤ 1) : ∀ x ∈ retained n F I J,|score n θ x| ≤ 1 := by
  intro x hx
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have a : ∑ j ∈ I,x j^2 ≤ J*I.card :=
    (sum_le_sum (s:=I) fun j _ =>
      (show x j^2 ≤ fuel n F j x by unfold fuel;exact le_add_of_nonneg_right (by positivity))).trans hx
  have h := (project_score ht tp ln x).trans (mul_le_mul_of_nonneg_left a (by positivity))
  have v := mul_le_mul_of_nonneg_right (unit_cost ln size) jp.le
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  linarith only [h,v,cut]

theorem score_bound (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ln : 0 ≤ L) (d : 4*L ≤ Dsize n p) (lg : 2 ≤ logInv n p)
    (kc : (I.card:ℝ) ≤ 2*logInv n p) (x : Vec p) :
    |score n θ x| ≤ logInv n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have a : ∑ j ∈ I,clip n x j^2 ≤ (I.card:ℝ)*((n:ℝ)/Dsize n p^2) := by
    have r := sum_le_sum (s:=I) fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (cap_core (cut_pos (n:=n) (p:=p)).le (x j)) 2
    simpa only [sum_const,nsmul_eq_mul,sq_abs,HD44.Six.cutoff,div_pow,
      Real.sq_sqrt np.le] using r
  apply le_of_sq_le_sq _ (by linarith)
  rw [sq_abs]
  refine (score_sq ht tp x).trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans ?_)
  rw [show L*((I.card:ℝ)*Dsize n p)/n * (I.card*((n:ℝ)/Dsize n p^2)) =
    L*(I.card:ℝ)^2 / Dsize n p by field_simp;ring,div_le_iff₀ dx]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) kc 2) ln,
    mul_le_mul_of_nonneg_right d (sq_nonneg (logInv n p))]

end Osc.Retain
end HD44.Six
