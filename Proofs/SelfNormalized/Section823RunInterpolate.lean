import SelfNormalized.Section823RunBracket
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

variable [NeZero p] {K : ℝ}

theorem row_size_six (x : Fin p → ℝ) : rawSize x ^ 6 ≤ ∑ j, (x j)^6 := by
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty
    (fun j => |x j|)
  unfold rawSize
  rw [h, (show Even 6 by decide).pow_abs]
  exact Finset.single_le_sum (s:=Finset.univ) (f:=fun k => (x k)^6)
    (fun _ _ => by positivity) (Finset.mem_univ j)

theorem size_six_le_width (x : Rows n p) :
    ∑ i, normalizedSize x i ^ 6 ≤ sixthWidth x := by
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ 1/(n:ℝ)^2))
  unfold normalizedSize
  simp_rw [div_pow]
  rw [← Finset.sum_div, show (√(n:ℝ))^6 = (n:ℝ)^3 by
    rw [show (√(n:ℝ))^6 = ((√(n:ℝ))^2)^3 by ring,Real.sq_sqrt (Nat.cast_nonneg n)]]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => row_size_six (x i))
    (by positivity)

/-- R₄ + R₃² from the manuscript, using the maximum norm on each row. -/
def tensorScale (x : Rows n p) : ℝ :=
  (1/(n:ℝ) + ∑ i, normalizedSize x i ^ 4) +
    (1/√(n:ℝ) + ∑ i, normalizedSize x i ^ 3)^2

def scaleFactor (K : ℝ) := (3 + 2*K)*(1 + √K)

theorem scaleFactor_pos (kn : 0 ≤ K) : 0 < scaleFactor K := by
  unfold scaleFactor
  positivity

/-- Interpolation at the sixth moment. No deterministic bound on an
empirical sixth moment is used. -/
theorem tensorScale_le [NeZero n] (x : Rows n p) (kn : 0 ≤ K)
    (size : ∑ i, normalizedSize x i ^ 2 ≤ K) :
    tensorScale x ≤ scaleFactor K * √(sixthWidth x) := by
  let y := normalizedSize x
  have y4 : (∑ i, y i^4)^2 ≤ K * sixthWidth x := by
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset (Fin n))
      (r:=fun i => y i^4) (f:=fun i => y i^2) (g:=fun i => y i^6)
      (fun i _ => sq_nonneg _) (fun i _ => by positivity) (fun i _ => by ring)
    exact cs.trans (mul_le_mul size (size_six_le_width x) (by positivity) kn)
  have root : ∑ i, y i^4 ≤ √K * √(sixthWidth x) := by
    rw [← Real.sqrt_mul kn, ← Real.sqrt_sq (by positivity : 0 ≤ ∑ i, y i^4)]
    exact Real.sqrt_le_sqrt y4
  have y3 : (∑ i, y i^3)^2 ≤ K * ∑ i, y i^4 := by
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset (Fin n))
      (r:=fun i => y i^3) (f:=fun i => y i^2) (g:=fun i => y i^4)
      (fun i _ => sq_nonneg _) (fun i _ => by positivity) (fun i _ => by ring)
    exact cs.trans (mul_le_mul_of_nonneg_right size (by positivity))
  have d : 1/(n:ℝ) ≤ √(sixthWidth x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1/(n:ℝ))]
    apply Real.sqrt_le_sqrt
    rw [div_pow, one_pow]
    exact le_add_of_nonneg_right (by positivity)
  have sq : (1/√(n:ℝ))^2 = 1/(n:ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  change 1/(n:ℝ) + (∑ i, y i^4) + (1/√(n:ℝ) + ∑ i, y i^3)^2 ≤ _
  calc
    _ ≤ (3+2*K)*(1/(n:ℝ) + (∑ i, y i^4)) := by
      linarith only [y3, sq, sq_nonneg (1/√(n:ℝ) - ∑ i, y i^3),
        show 0 ≤ ∑ i, y i^4 by positivity, show 0 ≤ K*(1/(n:ℝ)) by positivity]
    _ ≤ (3+2*K)*(√(sixthWidth x) + √K * √(sixthWidth x)) :=
      mul_le_mul_of_nonneg_left (add_le_add d root) (by positivity)
    _ = _ := by unfold scaleFactor; ring

/-- A law-dependent finite threshold for the normalized scatter trace.
This is the upper tail needed in the interpolation step. It holds under
the marginal sixth moment alone. -/
theorem size_upper_rate (P : RowLaw p) (M : ℝ) (hm : momentBound P 6 M) :
    ∃ K A : ℝ, 0 < K ∧ 0 < A ∧ ∀ n : ℕ, ∀ [NeZero n],
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | K ≤ ∑ i, normalizedSize x i ^ 2} ≤ A/(n:ℝ)^2 := by
  let μ := (P : Measure (Fin p → ℝ))
  let Y := fun x : Fin p → ℝ => rawSize x ^ 2
  have yp (x) : 0 ≤ Y x := sq_nonneg _
  have ym : Measurable Y := by
    have h := Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
      (f:=fun j (x : Fin p → ℝ) => |x j|) (fun j _ => (measurable_pi_apply j).abs)
    simpa only [Y, rawSize, Finset.sup'_apply] using h.pow_const (2:ℕ)
  have base : Integrable (fun x : Fin p → ℝ => 1 + ∑ j, (x j)^6) μ := by
    apply (integrable_const _).add
    apply integrable_finset_sum
    intro j _
    have eq (t : ℝ) : |t|^(6:ℝ) = t^(6:ℕ) := by
      rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,(show Even 6 by decide).pow_abs]
    simpa only [eq] using (hm j).1
  have mom (q : ℕ) (hq : q ≤ 3) : Integrable (fun x => Y x^q) μ := by
    refine base.mono' (ym.pow_const q).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (yp x) q)]
    by_cases h : Y x ≤ 1
    · exact (pow_le_one₀ (yp x) h).trans (le_add_of_nonneg_right (by positivity))
    · refine (pow_le_pow_right₀ (le_of_not_ge h) hq).trans ?_
      unfold Y
      rw [show (rawSize x^2)^3 = rawSize x^6 by ring]
      exact (row_size_six x).trans (le_add_of_nonneg_left zero_le_one)
  have int : Integrable Y μ := by simpa using mom 1 (by decide)
  let K := (∫ x,Y x ∂μ) + 4
  let A := (∫ x,Y x^3 ∂μ) + exp ((∫ x,Y x^2 ∂μ) + (∫ x,Y x^3 ∂μ))
  have kp : 0 < K := add_pos_of_nonneg_of_pos (integral_nonneg yp) (by norm_num)
  have ap : 0 < A := add_pos_of_nonneg_of_pos
    (integral_nonneg fun x => pow_nonneg (yp x) _) (exp_pos _)
  refine ⟨K,A,kp,ap,?_⟩
  intro n inst
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have bnd := raw_scatter_upper μ n (NeZero.pos n) Y ym yp int (mom 2 (by decide)) (mom 3 le_rfl)
  refine le_trans (measureReal_mono ?_) bnd
  intro x hx
  change K ≤ ∑ i, normalizedSize x i ^ 2 at hx
  unfold normalizedSize at hx
  simp_rw [div_pow, Real.sq_sqrt np.le] at hx
  rw [← Finset.sum_div,le_div_iff₀ np,mul_comm] at hx
  exact hx

end SelfNormalized.TwoRunBounds
end
