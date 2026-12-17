/-
  Sum the covariance-centre weights.  The bound below involves p only
  through the mass of the Hessian and applies to the two signed tilts.
-/
import SelfNormalized.Section816MeansW3

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B t Tm : ℝ}

namespace AvgW

theorem halfPrice_add (W V : AvgW p) (M M₆ D : ℝ) :
    (W.add V).halfPrice M M₆ D = W.halfPrice M M₆ D + V.halfPrice M M₆ D := by
  unfold halfPrice add
  simp only [add_mul, sum_add_distrib]
  ring

theorem halfPrice_smul (W : AvgW p) (c M M₆ D : ℝ) :
    (W.smul c).halfPrice M M₆ D = c * W.halfPrice M M₆ D := by
  unfold halfPrice smul
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem halfPrice_zero (M M₆ D : ℝ) : (zero : AvgW p).halfPrice M M₆ D = 0 := by
  simp [halfPrice, zero]

theorem halfPrice_fsum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → AvgW p) (M M₆ D : ℝ) :
    (fsum S f).halfPrice M M₆ D = ∑ i ∈ S, (f i).halfPrice M M₆ D := by
  induction S using Finset.induction_on with
  | empty => rw [fsum_empty, halfPrice_zero, sum_empty]
  | @insert a S ha ih => rw [fsum_insert ha, halfPrice_add, ih, sum_insert ha]

theorem halfPrice_s3 (j l m : Fin p) (c M M₆ D : ℝ) :
    (s3 j l m c).halfPrice M M₆ D = c * sqrt (D * M₆) := by
  unfold halfPrice s3
  simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  rw [Fintype.sum_eq_single j (fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun d _ => if_neg (fun h => ha h.1)),
    Fintype.sum_eq_single l (fun b hb => Finset.sum_eq_zero fun d _ => if_neg (fun h => hb h.2.1)),
    Fintype.sum_eq_single m (fun d hd => if_neg (fun h => hd h.2.2)), if_pos ⟨rfl, rfl, rfl⟩]

theorem halfPrice_s2 (j l : Fin p) (c M M₆ D : ℝ) :
    (s2 j l c).halfPrice M M₆ D = c * sqrt (D * M) := by
  unfold halfPrice s2
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul]
  rw [Fintype.sum_eq_single j (fun a ha => Finset.sum_eq_zero fun b _ => if_neg (fun h => ha h.1)),
    Fintype.sum_eq_single l (fun b hb => if_neg (fun h => hb h.2)), if_pos ⟨rfl, rfl⟩]

theorem halfPrice_sq (j : Fin p) (c M M₆ D : ℝ) :
    (sq j c).halfPrice M M₆ D = c * sqrt (D * M) := by
  simp [halfPrice, sq, ite_mul]

theorem halfPrice_s1 (j : Fin p) (c M M₆ D : ℝ) :
    (s1 j c).halfPrice M M₆ D = c * sqrt D := by
  simp [halfPrice, s1, ite_mul]

end AvgW

def covXPrice (N : ℕ) (t Tm M M₆ D : ℝ) : ℝ :=
  |t| / 2 / sqrt N *
    (2 * sqrt (D * M₆) + 16 * sqrt D + 20 * Tm * (sqrt (D * M) + sqrt D))

theorem covXW_halfPrice (j l : Fin p) (N : ℕ) (t Tm M M₆ D : ℝ) :
    (covXW j l t 1 Tm N).halfPrice M M₆ D = covXPrice N t Tm M M₆ D := by
  unfold covXW covXPrice
  simp only [AvgW.halfPrice_add, AvgW.halfPrice_smul, AvgW.halfPrice_s3,
    AvgW.halfPrice_sq, AvgW.halfPrice_s1, abs_one]
  ring

theorem centreW_halfPrice (N : ℕ) (t : ℝ) (ht : 0 ≤ Tm) (Reg : Finset (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ) (M M₆ D : ℝ) :
    (centreW N t Tm Reg H).halfPrice M M₆ D ≤
      (∑ j, ∑ l, |H j l|) / 2 * covXPrice N t Tm M M₆ D := by
  unfold centreW
  rw [AvgW.halfPrice_fsum, Finset.sum_product]
  simp only [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  split_ifs
  · rw [AvgW.halfPrice_smul, covXW_halfPrice]
  · rw [AvgW.halfPrice_zero]
    unfold covXPrice
    positivity

/-- A single scalar per unit of absolute Hessian mass. -/
def w3H0Price (N : ℕ) (M M₆ A B t Tm γ : ℝ) : ℝ :=
  (1152 * M + 1600) * halfCost N A B +
    covXPrice N t Tm M M₆ (halfCost N A B) + γ * (32 * A * (M + 1) / N)

theorem w3H0Half_price (d : Section811.dataClass6 P M κ K M₆) (h : HalfLaw P Q A B)
    (hk : k ≤ N) (ν : ProbabilityMeasure ℝ) (t : ℝ) (ht : 0 ≤ Tm)
    (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) :
    MeanLe (sample Q k) (w3H0Half N P ν t Tm Reg H)
      ((∑ j, ∑ l, |H j l|) / 2 * w3H0Price N M M₆ A B t Tm (centreQuartic ν t)) := by
  refine (w3H0Half_mean d h hk ν t ht Reg H).enlarge ?_
  unfold centrePrice w3H0Price
  linarith only [centreW_halfPrice N t ht Reg H M M₆ (halfCost N A B)]

/-- Under A/N + B ≤ U/N, extract the common N⁻¹, including from the
third-order fluctuation (one N⁻¹ᐟ² from each factor). -/
theorem w3H0Price_rate {γ U : ℝ} (hn : 0 < N) (ht : 0 ≤ Tm) (hM : 0 ≤ M) (h6 : 0 ≤ M₆)
    (hD : halfCost N A B ≤ U / N) :
    w3H0Price N M M₆ A B t Tm γ ≤
      ((1152 * M + 1600) * U + covXPrice 1 t Tm M M₆ U + γ * (32 * A * (M + 1))) / N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have hX : covXPrice N t Tm M M₆ (halfCost N A B) ≤ covXPrice N t Tm M M₆ (U / N) := by
    unfold covXPrice
    gcongr
  have e : covXPrice N t Tm M M₆ (U / N) = covXPrice 1 t Tm M M₆ U / N := by
    unfold covXPrice
    rw [div_mul_eq_mul_div U _ M₆, div_mul_eq_mul_div U _ M, Real.sqrt_div' _ hN.le,
      Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, Nat.cast_one, Real.sqrt_one]
    conv_rhs =>
      arg 2
      rw [← Real.sq_sqrt hN.le]
    ring
  rw [e] at hX
  have hY := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 1152 * M + 1600)
  unfold w3H0Price
  calc
    _ ≤ (1152 * M + 1600) * (U / N) + covXPrice 1 t Tm M M₆ U / N +
        γ * (32 * A * (M + 1) / N) := add_le_add (add_le_add hY hX) le_rfl
    _ = _ := by ring

end OrdinaryWildThreeHalves.Section813
