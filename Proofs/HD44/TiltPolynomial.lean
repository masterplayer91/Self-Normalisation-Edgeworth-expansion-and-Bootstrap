import HD44.TiltEnvelope
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

abbrev Directions (m : ℕ) := Fin 3 → Vec m

def coef (θ : Directions m) : Terms m → ℝ
  | .inl (j,i) => θ i j
  | .inr (i,j) => -(dot (θ i) (θ j))/2

def shift (θ : Directions m) (z : Space m) : Vec m :=
  fun j => ∑ i, weight i z * θ i j

theorem shift_eval (θ : Directions m) (z : Space m) (j : Fin m) :
    shift θ z j = θ 0 j + z.1 * θ 1 j + z.2.1 * θ 2 j := by
  simp [shift, weight, Fin.sum_univ_succ]
  ring

theorem smooth_coef (m : ℕ) : ContDiff ℝ ∞ (coef (m := m)) := by
  have eval (i : Fin 3) (j : Fin m) : ContDiff ℝ ∞ (fun x : Directions m => x i j) :=
    (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec m) i)
  rw [contDiff_pi]
  rintro (⟨j,i⟩|⟨i,j⟩)
  · simp only [coef]
    exact eval i j
  · simp only [coef, dot]
    exact (ContDiff.sum fun k _ => (eval i k).mul (eval j k)).neg.div_const 2

@[simp] lemma coef_zero (m : ℕ) : coef (0 : Directions m) = 0 := by
  funext i
  rcases i with ⟨j,i⟩|⟨i,j⟩ <;> simp [coef, dot]

lemma inner_shift (θ : Directions m) (z : Space m) (v : Vec m) :
    dot (shift θ z) v = ∑ i, weight i z * dot (θ i) v := by
  simp only [dot,shift,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma pair_shift (θ : Directions m) (z : Space m) :
    dot (shift θ z) (shift θ z) =
      ∑ i, ∑ j, weight i z * weight j z * dot (θ i) (θ j) := by
  rw [inner_shift]
  apply sum_congr rfl
  intro i _
  simp only [dot,shift,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros
  ring

lemma exponent (θ : Directions m) (z : Space m) :
    Laplace.lin feature z (coef θ) =
      dot (shift θ z) z.2.2 - dot (shift θ z) (shift θ z) / 2 := by
  rw [Laplace.lin_eval, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, pair_shift, sub_eq_add_neg]
  congr 1
  · simp only [feature,coef,dot,shift,sum_mul]
    apply sum_congr rfl
    intros
    apply sum_congr rfl
    intros
    ring
  · simp only [feature,coef,sum_div,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intros
    apply sum_congr rfl
    intros
    ring

end Tilt

end HD44.Six.Counts.SparseRank
