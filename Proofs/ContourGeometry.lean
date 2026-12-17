import Self_Normalized_Bootstrap

noncomputable section
open MeasureTheory Set Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open Specification ProjectionDisk EndpointVariance Experiments
variable {k p : ℕ}

private theorem sum_abs_sq (v : Fin k → ℝ) :
    (∑ i, |v i|)^2 ≤ (k:ℝ)*(∑ i,v i^2) := by
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin k)) (fun _=>(1:ℝ)) (fun i=>|v i|)

private theorem l1_from_energy (v : Fin k→ℝ) {U:ℝ} (hu:0≤U)
    (en:(∑ i,v i^2)≤U^2) : ∑ i, |v i| ≤ sqrt k * U := by
  have h := (sum_abs_sq v).trans (mul_le_mul_of_nonneg_left en (Nat.cast_nonneg k))
  have h' : (∑i,|v i|)^2≤(sqrt k*U)^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)];exact h
  have nn : 0≤sqrt k*U := mul_nonneg (sqrt_nonneg _) hu
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h' nn)

/-- Equation-level bounds at one retained contour. Here x = sqrt(ell p), y = sqrt(D).
The constant is independent of n, p and the size k of the projection. -/
theorem retained_contour_geometry (a ξ t : Fin k→ℝ) {C x y H : ℝ}
    (hC : 1≤C) (hx : 1≤x) (hy : 1≤y) (hH : 0≤H)
    (kbound : (k:ℝ)≤ C*y^2) (threshold : H≤C*x*y)
    (face : ∀i, |t i|≤H)
    (tilt : (∑i,a i^2) ≤ (C*sqrt k*(1+H))^2)
    (band : (∑i,ξ i^2) ≤ (y^2)^2) :
    let K:= C*C*(1+C)+C
    (∑i,‖contour a ξ i‖) ≤ K*y^3*x ∧
    (∑i,‖contour a ξ i*(t i:ℂ)‖) ≤ (K*C)*y^4*x^2 := by
  intro K
  have c0 : 0≤C := by linarith
  have x0 : 0≤x := by linarith
  have y0 : 0≤y := by linarith
  have H1 : 1+H ≤ (1+C)*x*y := by nlinarith [one_le_mul_of_one_le_of_one_le hx hy]
  have ks : sqrt k ≤ C*y := by
    have q : (sqrt (k:ℝ))^2≤(C*y)^2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg k),mul_pow]
      exact kbound.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg y))
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq q (mul_nonneg c0 y0))
  have f := l1_from_energy a (show 0≤C*sqrt k*(1+H) by positivity) tilt
  have g := l1_from_energy ξ (sq_nonneg y) band
  have ea : (∑ i,|a i|) ≤ (C*C*(1+C))*y^3*x := by
    calc _ ≤ C*(k:ℝ)*(1+H) := by
               convert f using 1
               nlinarith only [Real.sq_sqrt (Nat.cast_nonneg k),mul_assoc C (k:ℝ) (1+H),congrArg (fun v:ℝ=>C*v*(1+H)) (Real.sq_sqrt (Nat.cast_nonneg k))]
         _ ≤ C*(C*y^2)*((1+C)*x*y) := by gcongr
         _ = _ := by ring
  have ef : (∑ i,|ξ i|) ≤ C*y^3*x := by
    calc _ ≤ sqrt k * y^2 := g
         _ ≤ (C*y)*y^2 := mul_le_mul_of_nonneg_right ks (sq_nonneg y)
         _ ≤ (C*y)*y^2*x := le_mul_of_one_le_right (by positivity) hx
         _ = _ := by ring
  have ct i : ‖contour a ξ i‖ ≤ |a i|+|ξ i| := by
    unfold contour
    simpa [Complex.norm_real,norm_mul,Real.norm_eq_abs] using
      norm_add_le ((a i:ℝ):ℂ) (((ξ i:ℝ):ℂ)*Complex.I)
  have hz : (∑ i, ‖contour a ξ i‖) ≤ K*y^3*x := by
    apply (Finset.sum_le_sum (fun i _=>ct i)).trans
    rw [Finset.sum_add_distrib]
    dsimp [K];linarith
  refine ⟨hz,?_⟩
  calc _ ≤ (∑i,‖contour a ξ i‖)*H := by
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum;intro i _
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (face i) (norm_nonneg _)
       _ ≤ (K*y^3*x)*(C*x*y) := mul_le_mul hz threshold hH (by dsimp [K]; positivity)
       _ = _ := by ring

end SelfNormalized.CutProjection
