import SelfNormalized.Section823RunInterpolate
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

variable [NeZero n] [NeZero p] {K d A B η a : ℝ} {ν : ProbabilityMeasure ℝ}

/-- Excursions of the recomputed covariance in the very same experiment
and normalization as the conditional CDF. -/
def scatterBad (x : Rows n p) (d : ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ j k, d ≤ |scatterEntry (weighted (normalizedRows x) w) j k -
                     scatterEntry (normalizedRows x) j k|}

def scatterCost (p : ℕ) (K d : ℝ) := (p:ℝ)^2 * (48*exp 1*16^4*K/d^4)

omit [NeZero n] [NeZero p] in
theorem scatterCost_nn (p : ℕ) (kn : 0 ≤ K) (d : ℝ) : 0 ≤ scatterCost p K d := by
  unfold scatterCost
  positivity

/-- Uniform covariance control conditional on a given design. The proof
includes the all-zero case and uses the coordinate union bound only once. -/
theorem conditional_scatter (x : Rows n p) (kn : 0 ≤ K) (dp : 0 < d)
    (size : ∑ i, normalizedSize x i ^ 2 ≤ K)
    (choice : ν = runOneLaw ∨ ν = runTwoLaw) :
    (Measure.pi (fun _ : Fin n => (ν : Measure ℝ))).real (scatterBad x d) ≤
      scatterCost p K d * sixthWidth x := by
  let Q := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sp := Real.sqrt_pos.mpr np
  have env (i j) : |normalizedRows x i j| ≤ normalizedSize x i := by
    unfold normalizedRows normalizedSize
    rw [abs_div, abs_of_pos sp]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun k => |x i k|) (Finset.mem_univ j)) sp.le
  by_cases pos : 0 < ∑ i, normalizedSize x i ^ 4
  · let T := fun j k : Fin p =>
      {w | d ≤ |scatterEntry (weighted (normalizedRows x) w) j k -
        scatterEntry (normalizedRows x) j k|}
    have bnd (j k : Fin p) : Q.real (T j k) ≤ (48*exp 1*16^4*K/d^4)*sixthWidth x := by
      refine (actual_scatter_control (normalizedRows x) j k _ env pos ν choice d dp).trans ?_
      have z := mul_le_mul_of_nonneg_left (mul_le_mul size (size_six_le_width x) (by positivity) kn)
        (by positivity : 0 ≤ 48*exp 1*16^4/d^4)
      convert z using 1 <;> ring
    have eq : scatterBad x d = ⋃ j, ⋃ k, T j k := by simp [scatterBad, T, setOf_exists]
    rw [eq]
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ => (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum
        (fun k _ => bnd j k)))).trans_eq ?_)
    simp [scatterCost]
    ring
  · have small : ∑ i, normalizedSize x i ^ 4 = 0 := le_antisymm (le_of_not_gt pos) (by positivity)
    have row := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (fun i _ => show 0 ≤ normalizedSize x i ^ 4 by positivity)).mp small
    have null (i j) : normalizedRows x i j = 0 := by
      have z : normalizedSize x i = 0 :=
        (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (row i (Finset.mem_univ _))
      exact abs_nonpos_iff.mp ((env i j).trans_eq z)
    have empty : scatterBad x d = ∅ := by
      ext w
      simp [scatterBad, scatterEntry, weighted, null, not_le.mpr dp]
    rw [empty, measureReal_empty]
    exact mul_nonneg (scatterCost_nn p kn d) (sixthWidth_pos x).le

/-- This approximation condition may use any modified rank on multiplier
samples outside the scatter neighborhood. The first two bounds use the
natural R₄+R₃² size rather than a deterministic n⁻¹ bound. -/
def LocalExpansion (x : Rows n p) (η a d A B : ℝ) (h₀ h₁ : ℝ → ℝ) : Prop :=
  ∀ (ν : ProbabilityMeasure ℝ) (r : ℝ), runPair ν r →
    let h := fun t => h₀ t + r*h₁ t
    |h a| ≤ A*tensorScale x ∧
    (∀ b ∈ Icc (η/2) (1-η/2), |h b - h a| ≤ A*tensorScale x*|b-a|) ∧
    ∃ g : (Fin n → ℝ) → ℝ, (∀ w, w ∉ scatterBad x d → g w = rawRank (weighted x w)) ∧
      ∀ b ∈ Icc (η/2) (1-η/2),
        |(Measure.pi (fun _ : Fin n => (ν : Measure ℝ))).real {w | g w ≤ b} -
          (b + h b)| ≤ B*sixthWidth x

/-- Remove the scatter localization, and interpolate the coefficient
bounds at the actual random width. -/
theorem rankExpansion_of_local (x : Rows n p) (kn : 0 ≤ K) (dp : 0 < d) (an : 0 ≤ A)
    (size : ∑ i, normalizedSize x i ^ 2 ≤ K) (h₀ h₁ : ℝ → ℝ)
    (fit : LocalExpansion x η a d A B h₀ h₁) :
    RankExpansion x η a (sixthWidth x) (A*scaleFactor K)
      (B + scatterCost p K d) h₀ h₁ := by
  intro ν r law
  obtain ⟨bound,lip,g,agree,approx⟩ := fit ν r law
  have scale := mul_le_mul_of_nonneg_left (tensorScale_le x kn size) an
  rw [← mul_assoc] at scale
  refine ⟨bound.trans scale, fun b hb =>
    (lip b hb).trans (mul_le_mul_of_nonneg_right scale (abs_nonneg _)), ?_⟩
  intro b hb
  let Q := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
  let S := {w | g w ≤ b}
  let T := {w | rawRank (weighted x w) ≤ b}
  have st : S \ T ⊆ scatterBad x d := by
    intro w hw
    apply Classical.byContradiction
    intro good
    apply hw.2
    change rawRank (weighted x w) ≤ b
    rw [← agree w good]
    exact hw.1
  have ts : T \ S ⊆ scatterBad x d := by
    intro w hw
    apply Classical.byContradiction
    intro good
    apply hw.2
    change g w ≤ b
    rw [agree w good]
    exact hw.1
  have near : |Q.real S - Q.real T| ≤ Q.real (scatterBad x d) :=
    abs_sub_le_iff.mpr ⟨(le_measureReal_diff (measure_ne_top _ _)).trans (measureReal_mono st),
      (le_measureReal_diff (measure_ne_top _ _)).trans (measureReal_mono ts)⟩
  rw [abs_sub_comm] at near
  have paid := near.trans (conditional_scatter x kn dp size
    (law.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)))
  rw [add_mul, add_comm (B * sixthWidth x)]
  exact (abs_sub_le _ _ _).trans (add_le_add paid (approx b hb))

end SelfNormalized.TwoRunBounds
end
