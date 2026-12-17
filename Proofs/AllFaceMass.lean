import AllFaceCoefficients

/-! Finite all-level envelope of the clipped population polynomial. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix
open scoped BigOperators
open SelfNormalized.Specification SelfNormalized.Occupancy SelfNormalized.Experiments SelfNormalized.RowCoefficient
variable {k : ℕ}

theorem weighted_count (w : List (Slot k)) : grade degree w=w.length+scatterCount w := by
  induction w with
  | nil=>rfl
  | cons j w ih=>cases j <;> simp [grade,degree,scatterCount] at ih ⊢ <;> omega

theorem count_words (m : ℕ) {F : List (Slot k)→ℝ} {V : ℝ} (v0 : 0≤V)
    (b : ∀ w, grade degree w≤m → |F w|≤V) :
    |boxAction m F| ≤ ((m:ℝ)+1)^2 * (2*(1+(k:ℝ)))^m * V := by
  let a:ℝ:=2*(1+(k:ℝ))
  have one : 1≤a := by dsimp [a];linarith [Nat.cast_nonneg k (α:=ℝ)]
  have count (r : ℕ) (hr:r≤m) : ((2:ℝ)^r*(k:ℝ)^r)≤a^m := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (by dsimp [a];linarith) r).trans
        (pow_le_pow_right₀ one hr)
  have lev (r d:ℕ) (hr:r≤m) (hd:d≤m) :
      |∑pat:Fin r→Bool, if patternGrade pat=d then
        ∑lab:Fin r→Fin k,F (List.ofFn (make pat lab)) else 0|≤a^m*V := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑_pat:Fin r→Bool,(k:ℝ)^r*V := by
        apply Finset.sum_le_sum;intro pat _
        split
        next h =>
          apply (Finset.abs_sum_le_sum_abs ..).trans
          calc
            _ ≤ ∑ _lab:Fin r→Fin k,V := Finset.sum_le_sum fun lab _=> b _ (by rw [makeDegree,h];exact hd)
            _ = _ := by simp [nsmul_eq_mul,Fintype.card_fun]
        next h=>simpa using (mul_nonneg (by positivity : 0≤(k:ℝ)^r) v0)
      _ ≤ a^m*V := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (count r hr) v0
  have atD (d:ℕ) (hd:d≤m) : |boxAt d F|≤((m:ℝ)+1)*(a^m*V) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑_r∈Finset.range (d+1), a^m*V := Finset.sum_le_sum fun r hr =>lev r d (by have:=Finset.mem_range.mp hr;omega) hd
      _ ≤ _ := by simp [nsmul_eq_mul];gcongr
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑_d∈Finset.range (m+1),((m:ℝ)+1)*(a^m*V) :=
      Finset.sum_le_sum fun d hd=>atD d (by have:=Finset.mem_range.mp hd;omega)
    _ = _ := by simp [nsmul_eq_mul,a];ring

end SelfNormalized.RareGaussian
