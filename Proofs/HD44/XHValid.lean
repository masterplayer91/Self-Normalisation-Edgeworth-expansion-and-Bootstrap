import HD44.XHCost
import HD44.XHSlot
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open Mill Correction Osc.Cubic.Observed
variable {P : RowLaw p} {M k r b c d : ℝ}
variable [NeZero n] [NeZero p] {a : Fin p → ℂ}

theorem scale_four (n p : ℕ) [NeZero n] [NeZero p] :
    (n:ℝ)*(mu n p)^4 = (eps n p)^2/Dsize n p := by
  apply (eq_div_iff (zero_lt_one.trans_le size_lb).ne').mpr
  rw [eps,←mu_sq]
  ring

theorem scale_six (n p : ℕ) [NeZero n] [NeZero p] :
    (n:ℝ)*(mu n p)^6 = (eps n p)^4/Dsize n p^3 := by
  apply (eq_div_iff (pow_ne_zero 3 (zero_lt_one.trans_le size_lb).ne')).mpr
  rw [eps,←mu_sq]
  ring

theorem scale_price (mn : 0 ≤ M) (hp : 1 ≤ H) (kp : 1 ≤ k) (rp : 1 ≤ r)
    (lp : 1 ≤ L) (kd : k ≤ Dsize n p) (room : r ≤ H*(k*Dsize n p))
    (kl : k ≤ 2*logInv n p) (ke : k^3*eps n p ≤ 1)
    (h₁ : b ≤ exp (L*k*cap n p) * (momentCost M * (L*k) * (r*guard H) * mu n p^3))
    (h₂ : c ≤ exp (L*k*cap n p) * (momentCost M * (r*guard H)^2 * mu n p^4))
    (h₃ : d ≤ exp (L*k*cap n p + 2*(r*guard H)/Dsize n p) *
      (momentCost M * (r*guard H)^3 * mu n p^6)) :
    let X := base M L k*k*r*eps n p
    (n:ℝ)*b ≤ X ∧ (n:ℝ)*c ≤ X^2 ∧ (n:ℝ)*d ≤ X^4 ∧
    (n:ℝ)*(b+c+d) ≤ spread M H L * r := by
  have m := zero_le_one.trans (momentCost_one mn)
  have kn := zero_le_one.trans kp
  have rn := zero_le_one.trans rp
  have ln := zero_le_one.trans lp
  have gn := (guard_pos hp).le
  have gu := guard_le hp
  have mp := mu_pos (n:=n) (p:=p)
  have ep := eps_pos (n:=n) (p:=p)
  have eu := (le_mul_of_one_le_left ep.le (one_le_pow₀ kp)).trans ke
  have t := base_one mn lp kp
  obtain ⟨v,w,x⟩ := price_bound mn hp kp lp kd room
  have b₁ : (n:ℝ)*b ≤ base M L k*k*r*eps n p := by
    refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)).trans ?_
    rw [show (n:ℝ)*(exp (L*k*cap n p) * (momentCost M * (L*k) * (r*guard H) * mu n p^3)) =
      exp (L*k*cap n p) * momentCost M * L * k * (r*guard H) * eps n p by rw [eps]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right v kn)
      (mul_le_of_le_one_right rn gu) (by positivity) ((mul_nonneg (zero_le_one.trans t) kn))) ep.le
  have c₁ : (n:ℝ)*c ≤ base M L k*r^2*eps n p^2/Dsize n p := by
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)).trans ?_
    rw [show (n:ℝ)*(exp (L*k*cap n p) * (momentCost M * (r*guard H)^2 * mu n p^4)) =
      exp (L*k*cap n p) * momentCost M * (r*guard H)^2 * ((n:ℝ)*mu n p^4) by ring,scale_four,
      ←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (zero_le_one.trans size_lb)
    exact mul_le_mul_of_nonneg_right (mul_le_mul w (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right rn gu) 2) (by positivity) (zero_le_one.trans t)) (by positivity)
  have d₁ : (n:ℝ)*d ≤ base M L k*r^3*eps n p^4/Dsize n p^3 := by
    let y := L*k*cap n p + 2*(r*guard H)/Dsize n p
    refine (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg n)).trans ?_
    rw [show (n:ℝ)*(exp y * (momentCost M * (r*guard H)^3 * mu n p^6)) =
      exp y * momentCost M * (r*guard H)^3 * ((n:ℝ)*mu n p^6) by ring,scale_six,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans size_lb) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul x (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right rn gu) 3) (by positivity) (zero_le_one.trans t)) (by positivity)
  obtain ⟨v₁,v₂,v₃,v₄⟩ := sum_price ep eu kp size_lb rp hp t ke room b₁ c₁ d₁
  intro X
  refine ⟨v₁,v₂,v₃,?_⟩
  rw [mul_add,mul_add]
  refine v₄.trans ?_
  have a := amp ep kp kl ke
  have d := mul_le_mul_of_nonneg_left a (mul_nonneg (show 0 ≤ 1+H+H^2 by positivity)
    (mul_nonneg (zero_le_one.trans (price_one mn lp)) rn))
  unfold base spread
  linarith only [d]

end High
end HD44.Six.Counts.SparseRank.Pop
