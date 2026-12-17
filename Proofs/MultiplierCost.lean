import Self_Normalized_Bootstrap
section
open Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CapFourier

/-- Dimension-wise cost of the capped profile. The real contour cost is
exponential only in its sum of absolute values. For the imaginary
parts either their sum or their maximum can be used. -/
theorem cap_multiplier_cost {m : ℕ} (θ : Fin m → ℂ) {Q : ℝ} (hQ : 0 ≤ Q) :
    let x (i : Fin m) := |(θ i).re| * Q
    let y (i : Fin m) := |(θ i).im| * Q
    let u (i : Fin m) := ‖θ i‖*Q
    let F := ∏ i, (1+4*π*(exp (x i)+1+exp (x i)*((u i)^2+u i)))
    F ≤ (1+8*π)^m*exp (3*(∑ i,x i)+2*∑ i,y i) ∧
      ∀ H : ℝ, 0 ≤ H → (∀ i, y i ≤ H) →
        F ≤ (1+8*π)^m*exp (3*∑ i,x i)*(1+H)^(2*m) := by
  intro x y u F
  let K := 1+8*π
  have x0 i : 0 ≤ x i := mul_nonneg (abs_nonneg _) hQ
  have y0 i : 0 ≤ y i := mul_nonneg (abs_nonneg _) hQ
  have u0 i : 0 ≤ u i := mul_nonneg (norm_nonneg _) hQ
  have uu i : u i ≤ x i + y i := by
    simpa only [u,x,y,add_mul] using mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (θ i)) hQ
  have k0 : 0 ≤ K := by dsimp [K]; positivity
  have aux (i : Fin m) :
      1+4*π*(exp (x i)+1+exp (x i)*((u i)^2+u i)) ≤
        K*exp (x i)*(1+u i)^2 := by
    have ex := Real.one_le_exp_iff.mpr (x0 i)
    have epos := Real.exp_pos (x i)
    have f1 : 1 ≤ exp (x i)*(1+u i)^2 := one_le_mul_of_one_le_of_one_le ex
      (by nlinarith [u0 i, sq_nonneg (u i)])
    have f2 : exp (x i)+1+exp (x i)*((u i)^2+u i) ≤ 2*(exp (x i)*(1+u i)^2) := by
      nlinarith [mul_nonneg epos.le (u0 i), mul_nonneg epos.le (sq_nonneg (u i))]
    have b := mul_le_mul_of_nonneg_left f2 (show 0 ≤ 4*π by positivity)
    dsimp only [K]
    nlinarith only [b,f1]
  have pos (i : Fin m) : 0 ≤ 1+4*π*(exp (x i)+1+exp (x i)*((u i)^2+u i)) := by
    have := u0 i; positivity
  constructor
  · have f i : 1+u i ≤ exp (x i+y i) := by linarith [uu i,Real.add_one_le_exp (x i+y i)]
    have res (i : Fin m) : 1+4*π*(exp (x i)+1+exp (x i)*((u i)^2+u i)) ≤
      K*exp (3*x i+2*y i) := by
      apply (aux i).trans
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [u0 i]) (f i) 2)
        (mul_nonneg k0 (exp_pos _).le)).trans_eq
      rw [←Real.exp_nat_mul, mul_assoc, ←Real.exp_add]
      congr 2
      push_cast; ring
    apply (Finset.prod_le_prod (fun i _ => pos i) (fun i _ => res i)).trans_eq
    rw [Finset.prod_mul_distrib, ←Real.exp_sum, Finset.sum_add_distrib, ←Finset.mul_sum,
      ←Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro H hH h
    have f i : 1+u i ≤ exp (x i)*(1+H) := by
      have z := mul_nonneg (x0 i) hH
      have w := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x i)) (show 0 ≤ 1+H by linarith)
      nlinarith [uu i,h i]
    have res (i : Fin m) : 1+4*π*(exp (x i)+1+exp (x i)*((u i)^2+u i)) ≤
      (K*exp (3*x i))*(1+H)^2 := by
      apply (aux i).trans
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [u0 i]) (f i) 2)
        (mul_nonneg k0 (exp_pos _).le)).trans_eq
      rw [mul_pow, ←Real.exp_nat_mul, show K*exp (x i)*(exp ((2:ℕ)*x i)*(1+H)^2) =
        K*(exp (x i)*exp ((2:ℕ)*x i))*(1+H)^2 by ring, ←Real.exp_add]
      push_cast; congr 3; ring
    apply (Finset.prod_le_prod (fun i _ => pos i) (fun i _ => res i)).trans_eq
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
      Finset.prod_const,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
end SelfNormalized.CapFourier
end
end
