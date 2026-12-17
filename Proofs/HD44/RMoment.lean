import HD44.RMomentDot
import HD44.RMomentWeight
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {m k : ℕ} [NeZero m] {S : Set (Vec m)} {h : Vec m} {c B L q : ℝ}


def momentCost (c B L : ℝ) :=
  (1 + |auxiliaryMoment| + 9 * (Nat.factorial 12:ℝ)) * (1 + exp (momentExponent c B L))

theorem momentCost_one (c B L : ℝ) : 1 ≤ momentCost c B L := by
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  · exact le_add_of_nonneg_right (exp_pos _).le

lemma moment_factor (c B L : ℝ) (kp : 1 ≤ k) :
    1 + |auxiliaryMoment| + (Nat.factorial 12:ℝ)*((exp (momentExponent c B L))^k+8)
    ≤ momentCost c B L ^ k := by
  let a := 1 + |auxiliaryMoment|
  let f := (Nat.factorial 12:ℝ)
  let v := exp (momentExponent c B L)
  have an : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have fn : 0 ≤ f := by unfold f; positivity
  have vn : 0 ≤ v := (exp_pos _).le
  have b : v^k ≤ (1+v)^k := pow_le_pow_left₀ vn (le_add_of_nonneg_left zero_le_one) k
  have g : 1 ≤ (1+v)^k := one_le_pow₀ (le_add_of_nonneg_right vn)
  have t : 1 ≤ a + 9*f := le_add_of_le_of_nonneg an (by positivity)
  unfold momentCost
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ t (by omega)) (zero_le_one.trans g))
  simp only [←show a = 1+|auxiliaryMoment| from rfl, ←show f = (Nat.factorial 12:ℝ) from rfl,
    ←show v = exp (momentExponent c B L) from rfl]
  linarith only [mul_le_mul_of_nonneg_left b fn,le_mul_of_one_le_right fn g,
    le_mul_of_one_le_right (zero_le_one.trans an) g]

/-- Twelfth moments on a fixed Gaussian event at the directional scale
1/q. The cost is exponential in the selected size k, independent of the
ambient dimension and the number of rows. -/
theorem masked_moment (ms : MeasurableSet S) (cp : 0 < c) (cq : c ≤ q)
    (kp : 1 ≤ k) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (base : exp (-(L*k)*(1+q^2)) ≤ (freq m).real S)
    (hh : dot h h ≤ B*k/q^2) (i : Fin 3) :
    Integrable (fun z => mask S z * (|weight i z|^12 + |dot h z.2.2|^12)) (law m) ∧
    (∫ z,mask S z * (|weight i z|^12 + |dot h z.2.2|^12) ∂law m)
      ≤ momentCost c B L ^ k * (freq m).real S := by
  obtain ⟨ia,ba⟩ := marked_weight ms i
  obtain ⟨ib,bb⟩ := marked_dot ms cp cq bn ln base hh
  simp only [mul_add]
  refine ⟨ia.add ib,?_⟩
  rw [integral_add ia ib]
  refine (add_le_add ba bb).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (moment_factor c B L kp) measureReal_nonneg

end HD44.Six.Counts.SparseRank.Tilt.Jet
