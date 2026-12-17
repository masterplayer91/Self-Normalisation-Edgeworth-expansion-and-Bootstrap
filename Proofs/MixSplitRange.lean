import MixSmoothMass
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

theorem signal_range {p m n : ℕ} (np : 0 < n) (mn : m ≤ n) {L : ℝ} (hL : 0 < L)
    (P : RowLaw p) (mass1 : (P : Measure (Vec p)).real (discard L) < 1)
    [IsProbabilityMeasure (boundedLaw P L)] (s : ℕ) (u w : State p)
    (hu : ‖u‖ ≤ (s:ℝ)) (hw : ‖w.1‖ ≤ (n:ℝ)) :
    ∀ᵐ x ∂goodRows P L m, ∀ j, |(u+w).1 j +
      Smooth.block (boundedLaw P L) n x (Fin.castAdd p j)| ≤
        (n:ℝ)*(1+s+2*(L+L^2+1)) := by
  have bd := Smooth.lift_ae P hL mass1
  have cb (j : Fin (p+p)) : |Smooth.center (boundedLaw P L) j| ≤ L+L^2+1 := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (integrable_const (L+L^2+1)) _).trans_eq
    · simp
    filter_upwards [bd] with x hx
    rw [Real.norm_eq_abs]
    exact hx j
  have all : ∀ᵐ x ∂goodRows P L m, ∀ i : Fin m, ∀ j, |Smooth.lift (x i) j| ≤ L+L^2+1 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin m => boundedLaw P L) (i:=i)).eventually bd
  filter_upwards [all] with x hx
  intro j
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  have hj : |(u+w).1 j| ≤ (s:ℝ) + n := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (u+w).1 j).trans ((norm_add_le u.1 w.1).trans
      (add_le_add ((norm_fst_le u).trans hu) hw))
  have hstep : |stepSize n| ≤ 1 := by
    rw [abs_of_nonneg (by unfold stepSize; positivity)]
    exact step_le_one np
  have block (l : Fin (p+p)) : |Smooth.block (boundedLaw P L) n x l| ≤
      (n:ℝ)*(2*(L+L^2+1)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hi (i : Fin m) (_ : i ∈ univ) :
        |stepSize n * Smooth.centered (boundedLaw P L) (x i) l| ≤ 2*(L+L^2+1) := by
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hstep).trans
      exact (abs_sub ..).trans ((add_le_add (hx i l) (cb l)).trans_eq (two_mul _).symm)
    apply (sum_le_sum hi).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mn) (by positivity)
  apply (abs_add_le ..).trans
  apply (add_le_add hj (block _)).trans
  nlinarith [le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) s) n1]

end SelfNormalized.FixedEndpoint.Mixed

#print axioms SelfNormalized.FixedEndpoint.Mixed.signal_range
