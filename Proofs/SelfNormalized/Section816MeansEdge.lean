/-
  The positive part of the parent edge centre is a quartic width.
  Sum over the block sieve only after reducing the four factors to
  diagonal quartic terms.  The resulting price uses the deterministic
  third-derivative tensors and the cube of each block cardinality.
-/
import SelfNormalized.Section816MeansCross
import SelfNormalized.Section814ILGood

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B : ℝ}

theorem MeanLe.decErr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : Finset (Fin p) → α → ℝ} {c : Finset (Fin p) → ℝ}
    (S : Finset (Fin p)) (d : ℕ) (hg : ∀ J, MeanLe μ (g J) (c J)) :
    MeanLe μ (fun a => Section811.decErr S (fun J => g J a) d) (Section811.decErr S c d) := by
  unfold Section811.decErr
  refine MeanLe.sum _ fun i _ => MeanLe.sum _ fun J _ => ?_
  by_cases hj : J ⊆ S
  · simpa only [if_pos hj] using hg J
  · simp only [if_neg hj]
    exact ⟨integrable_zero _ _ _, by simp⟩

theorem decErr_sum_rows (T : Finset (Fin p)) (d : ℕ) (f : Fin N → Finset (Fin p) → ℝ) :
    ∑ i, Section811.decErr T (f i) d =
      Section811.decErr T (fun J => ∑ i, f i J) d := by
  unfold Section811.decErr
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun J _ => by split_ifs <;> simp

theorem decErr_weight_right (T : Finset (Fin p)) (d : ℕ) (f : Finset (Fin p) → ℝ) (c : ℝ) :
    Section811.decErr T (fun J => f J * c) d = Section811.decErr T f d * c := by
  simp only [mul_comm _ c]
  exact Section811.decErr_smul T f c d

def refCoeff (ν : ProbabilityMeasure ℝ) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) : ℝ :=
  (∑ e : Fin 4, |Section811.edgeκ ν e|) * (∑ ι, |D3 J ι|) *
    (3 * (|s * Section811.m3c ν| / 2 + |Section811.σc ν * s| / 2) * (J.card : ℝ) ^ 2)

theorem refCoeff_nonneg (ν : ProbabilityMeasure ℝ) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) :
    0 ≤ refCoeff ν s D3 J := by
  unfold refCoeff
  positivity

theorem quartic_block (J : Finset (Fin p)) (u : Fin p → ℝ) :
    (∑ j ∈ J, u j ^ 2) * (∑ j ∈ J, |u j|) ^ 2 ≤
      (J.card : ℝ) ^ 2 * ∑ j ∈ J, u j ^ 4 := by
  have h₁ := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => |u j|)
  have h₂ := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => u j ^ 2)
  simp only [sq_abs] at h₁
  simp only [← pow_mul, show (2:ℕ) * 2 = 4 by decide] at h₂
  calc
    _ ≤ (∑ j ∈ J, u j ^ 2) * (J.card * ∑ j ∈ J, u j ^ 2) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = J.card * (∑ j ∈ J, u j ^ 2) ^ 2 := by ring
    _ ≤ J.card * (J.card * ∑ j ∈ J, u j ^ 4) :=
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
    _ = _ := by ring

theorem refRw_sum_le (ν : ProbabilityMeasure ℝ) (s : ℝ) (x : Rows N p)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) :
    ∑ i, Section811.refRw ν s x D3 i J ≤ refCoeff ν s D3 J * ∑ j ∈ J, P4 x j j := by
  have e (j : Fin p) : P4 x j j = ∑ i, Section811.colA x j i ^ 4 :=
    sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [sum_comm (s := J), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Section811.refRw refCoeff
  have q := quartic_block J (fun j => Section811.colA x j i)
  rw [mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q
    (by positivity : 0 ≤ 3 * (|s * Section811.m3c ν| / 2 + |Section811.σc ν * s| / 2)))
      (by positivity : 0 ≤ (∑ e : Fin 4, |Section811.edgeκ ν e|) * (∑ ι, |D3 J ι|))).trans_eq
      (by ring) |>.trans' (by apply le_of_eq; ring)

def refBlockHalf (N : ℕ) (ν : ProbabilityMeasure ℝ) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (J : Finset (Fin p)) (a : Rows k p) : ℝ :=
  refCoeff ν s D3 J * ∑ j ∈ J, quarticHalf N j j a

def refHalf (N : ℕ) (ν : ProbabilityMeasure ℝ) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ)
    (a : Rows k p) : ℝ := Section811.decErr T (fun J => refBlockHalf N ν s D3 J a) d

theorem refHalf_nonneg (N : ℕ) (ν : ProbabilityMeasure ℝ) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ)
    (a : Rows k p) : 0 ≤ refHalf N ν s D3 T d a :=
  Section811.decErr_nonneg' T _ (fun J => mul_nonneg (refCoeff_nonneg ν s D3 J)
    (sum_nonneg fun j _ => quarticHalf_nonneg N j j a)) d

theorem refHalf_measurable (N : ℕ) (ν : ProbabilityMeasure ℝ) (s : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ) :
    Measurable (refHalf (k := k) N ν s D3 T d) := by
  unfold refHalf Section811.decErr refBlockHalf
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun J _ => ?_
  by_cases hj : J ⊆ T
  · simp only [if_pos hj]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => quarticHalf_measurable N j j)
  · simp only [if_neg hj]
    exact measurable_const

theorem refHalf_mean (data : dataClass P M κ K) (law : HalfLaw P Q A B) (hk : k ≤ N)
    (ν : ProbabilityMeasure ℝ) (s : ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (T : Finset (Fin p)) (d : ℕ) :
    MeanLe (sample Q k) (refHalf N ν s D3 T d)
      (Section811.decErr T (fun J => refCoeff ν s D3 J * J.card) d * (32 * A * (M + 1) / N)) := by
  rw [← decErr_weight_right]
  refine MeanLe.decErr T d fun J => ?_
  have h := (MeanLe.sum J fun j _ => quarticHalf_mean data law hk j j).scale (refCoeff_nonneg ν s D3 J)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  exact h

theorem refHalf_split (hn : 0 < k + l) (x : Rows (k + l) p)
    (hm : ∀ j, |(∑ i, x i j) / ((k + l : ℕ) : ℝ)| ≤ 1)
    (hq : ∀ j, |Section811.Q0 x j j / ((k + l : ℕ) : ℝ) - 1| ≤ 1 / 12)
    (ν : ProbabilityMeasure ℝ) (s : ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (T : Finset (Fin p)) (d : ℕ) :
    ∑ i, Section811.decErr T (Section811.refRw ν s x D3 i) d ≤
      halvesWidth (refHalf (k + l) ν s D3 T d) (refHalf (k + l) ν s D3 T d) x := by
  unfold halvesWidth refHalf
  rw [decErr_sum_rows, ← Section811.decErr_add]
  refine Section811.decErr_le_of _ _ _ _ fun J _ _ => ?_
  refine (refRw_sum_le ν s x D3 J).trans ?_
  unfold refBlockHalf
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => P4_le_halves hn x j j hm hq)
    (refCoeff_nonneg ν s D3 J)

end OrdinaryWildThreeHalves.Section813
