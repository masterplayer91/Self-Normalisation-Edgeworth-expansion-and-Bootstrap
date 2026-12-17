import HD44.WXPolarRow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
variable {a v : Fin n → ℂ} {u : Fin n → ℝ} {r : ℝ}

variable {D E : ℝ} {k : ℕ}

def polarFactor : ℝ := 128^4 + 128 + unitCost 1
def polarThreshold (D : ℝ) := polarFactor * D
def polarPrice (D : ℝ) :=
  (1 + (exp 4+keepCost)*(unitCost 1+polarFactor))*D

theorem polarFactor_one : 1 ≤ polarFactor := by
  unfold polarFactor
  linarith only [nnCost 1]

theorem polarThreshold_one (dp : 1 ≤ D) : 1 ≤ polarThreshold D :=
  one_le_mul_of_one_le_of_one_le polarFactor_one dp

theorem polarPrice_one (dp : 1 ≤ D) : 1 ≤ polarPrice D := by
  apply one_le_mul_of_one_le_of_one_le _ dp
  have h := nnCost 1
  have h' := zero_le_one.trans polarFactor_one
  unfold keepCost
  exact le_add_of_nonneg_right (by positivity)

theorem polar_scale (dp : 1 ≤ D) (kp : 1 ≤ k) (ep : 0 < E)
    (h3 : (∑ i,u i^3)^4 ≤ D^k*E) (h6 : (∑ i,u i^6) ≤ D^k*E)
    (small : polarThreshold D ^ k * E < 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 128*(∑ i,u i^3) ≤ r ∧
      128*(∑ i,u i^6) ≤ r^4 ∧ unitCost 1 * (∑ i,u i^6) ≤ 1 ∧
      (exp 4+keepCost)*(unitCost 1 * (∑ i,u i^6) + r^4) ≤ polarPrice D ^ k * E := by
  let x := D^k*E
  have dd := zero_lt_one.trans_le dp
  have xp : 0 < x := by unfold x; positivity
  have fp := zero_lt_one.trans_le polarFactor_one
  have uc := nnCost 1
  have up : polarFactor*x < 1 := by
    have b := mul_le_mul_of_nonneg_right (le_self_pow₀ polarFactor_one (Nat.ne_of_gt kp)) xp.le
    rw [polarThreshold,mul_pow,mul_assoc] at small
    exact b.trans_lt small
  let r := √(√(polarFactor*x))
  have rp : 0 < r := by unfold r; positivity
  have eq : r^4 = polarFactor*x := by
    unfold r
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have c : unitCost 1 * (∑ i,u i^6) ≤ unitCost 1*x := mul_le_mul_of_nonneg_left h6 uc
  refine ⟨r,rp,?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact (not_lt_of_ge (one_le_pow₀ h.le)) (eq.trans_lt up)
  · have b : (128*(∑ i,u i^3))^4 ≤ r^4 := by
      rw [mul_pow,eq]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by unfold polarFactor; linarith only [uc]) xp.le)
    exact le_of_not_gt (fun h => (not_lt_of_ge b) (pow_lt_pow_left₀ h rp.le (by decide)))
  · rw [eq]
    exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by unfold polarFactor; linarith only [uc]) xp.le)
  · exact c.trans ((mul_le_mul_of_nonneg_right
      (show unitCost 1 ≤ polarFactor by unfold polarFactor; linarith) xp.le).trans up.le)
  · have k0 : 0 ≤ exp 4+keepCost := by unfold keepCost; positivity
    rw [eq,polarPrice,mul_pow,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (add_le_add c le_rfl) k0).trans ?_
    rw [←add_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ xp.le
    have p : 0 ≤ (exp 4+keepCost)*(unitCost 1+polarFactor) := by positivity
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right p) (Nat.ne_of_gt kp))

end HD44.Six.Counts.SparseRank.Tiles
