import SelfNormalized.Section826WeightSegment
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {x : E} {W A B D : ℝ} {f g : E → ℂ}
variable {ι : Type*}

/-- On an open set O, control all derivatives at x with a frequency
factor W per derivative. -/
def JetBound (O : Set E) (x : E) (n : ℕ) (W A : ℝ) (f : E → ℂ) : Prop :=
  ContDiffOn ℝ n f O ∧ ∀ j : ℕ, j ≤ n →
    ‖iteratedFDeriv ℝ j f x‖ ≤ A * W^j

theorem JetBound.mul (hf : JetBound O x n W A f) (hg : JetBound O x n W B g)
    (op : IsOpen O) (hx : x ∈ O) (wa : 1 ≤ W) (an : 0 ≤ A) (bn : 0 ≤ B) :
    JetBound O x n W (2^n * A * B) (fun y => f y * g y) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro j hj
  have wn := zero_le_one.trans wa
  have h := norm_iteratedFDerivWithin_mul_le hf.1 hg.1 op.uniqueDiffOn hx (n:=j)
    (by exact_mod_cast hj)
  simp_rw [iteratedFDerivWithin_of_isOpen _ op hx] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (A*B*W^j) := by
      apply Finset.sum_le_sum
      intro i hi
      have ij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 i (ij.trans hj)) (by positivity))
        (hg.2 (j-i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show W^j = W^i * W^(j-i) from by rw [← pow_add, Nat.add_sub_of_le ij]]
      ac_rfl
    _ = (2:ℝ)^j * (A*B*W^j) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
      (by positivity)).trans_eq (by ac_rfl)

theorem JetBound.const (wa : 1 ≤ W)
    {a : ℂ} (ha : ‖a‖ ≤ A) : JetBound O x n W A (fun _ => a) := by
  refine ⟨contDiffOn_const, ?_⟩
  intro j _
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using ha
  | succ j =>
    have an := (norm_nonneg _).trans ha
    have wn := zero_le_one.trans wa
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    positivity

theorem jetBound_prod (op : IsOpen O) (hx : x ∈ O) (wa : 1 ≤ W) (an : 0 ≤ A)
    (u : Finset ι) (v : ι → E → ℂ) (h : ∀ i, JetBound O x n W A (v i)) :
    JetBound O x n W ((2^n * A)^u.card) (fun y => ∏ i ∈ u, v i y) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact JetBound.const wa (by simp)
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_not_mem hi, pow_succ']
    exact (h i).mul ih op hx wa an (by positivity)

def segmentCost (n : ℕ) (D : ℝ) := (n.factorial : ℝ) * (2 * (1+D)) * D^n

theorem segment_jet (op : IsOpen O) (hx : x ∈ O) (wd : 1 ≤ D)
    {s : ℝ} (ws : 1+|s| ≤ W) {ψ : E → ℝ} (hψ : ContDiffOn ℝ n ψ O)
    (bd : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ D) :
    JetBound O x n W (segmentCost n D) (fun y => segmentProfile s (ψ y)) := by
  have h : ContDiff ℝ n (segmentProfile s) := (segmentProfile_smooth s).of_le (mod_cast le_top)
  refine ⟨h.comp_contDiffOn hψ, ?_⟩
  intro j hj
  have dn := zero_le_one.trans wd
  have wa := (le_add_of_nonneg_right (abs_nonneg s) : 1 ≤ 1+|s|).trans ws
  have wn := zero_le_one.trans wa
  have r : |ψ x| ≤ D := by simpa [norm_iteratedFDeriv_zero] using bd 0 (Nat.zero_le _)
  have hC (i : ℕ) (ij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i (segmentProfile s) univ (ψ x)‖ ≤ 2*(1+D) * W^j := by
    rw [iteratedFDerivWithin_univ]
    refine (segmentProfile_bound s (ψ x) i).trans ?_
    exact mul_le_mul (by linarith) ((pow_le_pow_left₀ (by positivity) ws i).trans
      (pow_le_pow_right₀ wa ij)) (by positivity) (by positivity)
  have hD (i : ℕ) (ip : 1 ≤ i) (ij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i ψ O x‖ ≤ D^i := by
    rw [iteratedFDerivWithin_of_isOpen _ op hx]
    exact (bd i (ij.trans hj)).trans (by simpa using pow_le_pow_right₀ wd ip)
  have b := norm_iteratedFDerivWithin_comp_le h.contDiffOn hψ (n:=j) (by exact_mod_cast hj)
    uniqueDiffOn_univ op.uniqueDiffOn (mapsTo_univ _ _) hx hC hD
  rw [iteratedFDerivWithin_of_isOpen _ op hx] at b
  refine b.trans ?_
  have f : (j.factorial:ℝ) ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hj
  exact (mul_le_mul (mul_le_mul_of_nonneg_right f (by positivity)) (pow_le_pow_right₀ wd hj)
    (by positivity) (by positivity)).trans_eq (by unfold segmentCost; ac_rfl)

#print axioms segment_jet
#print axioms jetBound_prod

end SelfNormalized.TwoRunBounds
end
