import HD44.XHBounds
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

def price (M L : ℝ) := exp (2*L^2)*momentCost M*L
def guard (H : ℝ) := (16*H)⁻¹
def base (M L k : ℝ) := price M L * exp (k/4)
def spread (M H L : ℝ) := (1+H+H^2)*price M L

theorem guard_pos (hp : 1 ≤ H) : 0 < guard H := by
  unfold guard
  have : 0 < H := zero_lt_one.trans_le hp
  positivity

theorem guard_le (hp : 1 ≤ H) : guard H ≤ 1 := by
  unfold guard
  apply inv_le_one_of_one_le₀
  linarith

theorem price_one (mn : 0 ≤ M) (lp : 1 ≤ L) : 1 ≤ price M L :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity))
    (momentCost_one mn)) lp

theorem base_one (mn : 0 ≤ M) (lp : 1 ≤ L) (kp : 1 ≤ k) : 1 ≤ base M L k :=
  one_le_mul_of_one_le_of_one_le (price_one mn lp) (one_le_exp (by linarith))

theorem spread_nn (mn : 0 ≤ M) (hp : 1 ≤ H) (lp : 1 ≤ L) : 0 ≤ spread M H L :=
  mul_nonneg (by nlinarith) (zero_le_one.trans (price_one mn lp))

theorem cap_bound (kd : k ≤ Dsize n p) (kp : 1 ≤ k) :
    L*k*cap n p ≤ 2*L^2 + k/8 := by
  have a := Osc.Cubic.mu_cut n p
  change cap n p^2*Dsize n p = 1 at a
  have kn := zero_le_one.trans kp
  have hc := (mul_le_mul_of_nonneg_left kd (sq_nonneg (cap n p))).trans_eq a
  nlinarith only [sq_nonneg (4*L-k*cap n p),mul_le_mul_of_nonneg_right hc kn]

theorem marks_bound (hp : 1 ≤ H) (room : r ≤ H*(k*Dsize n p)) :
    2*(r*guard H)/Dsize n p ≤ k/8 := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have t := mul_le_mul_of_nonneg_right room (guard_pos hp).le
  apply (div_le_iff₀ dp).mpr
  refine (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  have h := zero_lt_one.trans_le hp
  unfold guard
  field_simp
  ring

theorem price_bound (mn : 0 ≤ M) (hp : 1 ≤ H) (kp : 1 ≤ k)
    (lp : 1 ≤ L) (kd : k ≤ Dsize n p) (room : r ≤ H*(k*Dsize n p)) :
    exp (L*k*cap n p) * momentCost M * L ≤ base M L k ∧
    exp (L*k*cap n p) * momentCost M ≤ base M L k ∧
    exp (L*k*cap n p + 2*(r*guard H)/Dsize n p) * momentCost M ≤ base M L k := by
  have m := zero_le_one.trans (momentCost_one mn)
  have l := zero_le_one.trans lp
  have t := cap_bound (L:=L) kd kp
  have u := marks_bound hp room
  have eq : base M L k = exp (2*L^2+k/4)*momentCost M*L := by
    rw [base,price,exp_add]; ring
  rw [eq]
  have e := exp_le_exp.mpr (show L*k*cap n p ≤ 2*L^2+k/4 by linarith)
  have e' := exp_le_exp.mpr (show L*k*cap n p + 2*(r*guard H)/Dsize n p ≤ 2*L^2+k/4 by linarith)
  have z := le_mul_of_one_le_right (show 0 ≤ exp (2*L^2+k/4)*momentCost M by positivity) lp
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e m) l,
    (mul_le_mul_of_nonneg_right e m).trans z,
    (mul_le_mul_of_nonneg_right e' m).trans z⟩

end High
end HD44.Six.Counts.SparseRank.Pop
