import HD44.FittedEnvelope
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

theorem width_cutoff (T : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ q, Location n p q T → ∀ k, k ≤ order n p → blurWidth n p k q ≤ 1 := by
  have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).const_mul ((2:ℝ)^100)
  rw [mul_zero] at t
  obtain ⟨W,hw⟩ := eventually_atTop.1
    (t.eventually (gt_mem_nhds (show 0 < 1/(2*(|T|+1)) by positivity)))
  refine ⟨exp (-max W 2)^4,by positivity,?_⟩
  intro n p hn hp rate q loc k kh
  obtain ⟨uw,u⟩ := max_le_iff.mp (cutoff_log rate).le
  obtain ⟨_,ku,_,eu⟩ := small_order u kh
  have qr := loc.sp
  have ql : 1/(2*(|T|+1)) ≤ q := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(|T|+1))).mpr
    have pp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    have z : exp (-(q^2)/2) ≤ T*q := by
      have z := loc.price
      rw [←mul_div_assoc] at z
      exact (le_mul_of_one_le_left (exp_pos _).le pp).trans ((div_le_iff₀ qr).mp z)
    have l := Real.add_one_le_exp (-(q^2)/2)
    rcases le_total q 1 with r|r
    · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self T) qr.le]
    · nlinarith [abs_nonneg T]
  apply (div_le_iff₀ qr).mpr
  rw [one_mul,←rate_eq]
  have e : eps n p^4 ≤ eps n p := pow_le_of_le_one eps_pos.le eu (by decide)
  have a : 2^100*(logInv n p)^100*eps n p < 1/(2*(|T|+1)) := by
    have h := hw _ uw
    rw [←mul_assoc,show exp (-logInv n p) = eps n p by
      rw [logInv,neg_neg,exp_log eps_pos]] at h
    exact h
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ku 100)
    e (by positivity) (by positivity)).trans ?_
  rw [mul_pow]
  exact a.le.trans ql

def heightB (n p k : ℕ) (J : ℝ) := √(J*((k:ℝ)*Dsize n p))
def scaleB (n p k : ℕ) (J q : ℝ) := blurWidth n p k q / heightB n p k J

theorem smoothing (loc : Location n p q T) (ku : 1 ≤ (k:ℝ))
    (j : 2*(|Counts.massCost T κ+5|+9) ≤ J)
    (sm : blurWidth n p k q ≤ 1) :
    0 < scaleB n p k J q ∧ scaleB n p k J q ≤ 1 ∧ 0 < heightB n p k J ∧
    scaleB n p k J q * heightB n p k J = blurWidth n p k q ∧
    blockExponent n p k T κ + log (8*k) ≤ heightB n p k J^2/2 := by
  have dx := size_lb (n:=n) (p:=p)
  have kd := one_le_mul_of_one_le_of_one_le ku dx
  have jp : 1 ≤ J := by linarith [abs_nonneg (Counts.massCost T κ+5)]
  have hj := one_le_mul_of_one_le_of_one_le jp kd
  have h : 1 ≤ heightB n p k J := Real.one_le_sqrt.mpr hj
  have hp : 0 < heightB n p k J := zero_lt_one.trans_le h
  have k' : 0 < (k:ℝ) := by linarith
  have qp := loc.sp
  have r := goal_pos (n:=n) (p:=p)
  unfold scaleB
  refine ⟨div_pos (by unfold blurWidth;positivity) hp,div_le_one_of_le₀ (sm.trans h) hp.le,
    hp,div_mul_cancel₀ _ hp.ne',?_⟩
  rw [heightB,Real.sq_sqrt (zero_le_one.trans hj)]
  unfold blockExponent
  have a := le_mul_of_one_le_right k'.le dx
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 8*(k:ℝ)),a,kd,
    mul_le_mul_of_nonneg_right j (zero_le_one.trans kd),
    mul_le_mul_of_nonneg_right (le_abs_self (Counts.massCost T κ+5)) (zero_le_one.trans kd)]

end Cubic
end Uniform
end HD44.Six
