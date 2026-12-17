import AllFaceMass

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix
open scoped BigOperators
open SelfNormalized.Specification SelfNormalized.Occupancy SelfNormalized.Experiments SelfNormalized.RowCoefficient
variable {k : ℕ}

theorem tested_all_levels (P : RowLaw k) (τ x : ℝ) (n m : ℕ) (hx : 1≤x)
    (hb : logBudget P τ x n) (A R : Mat k) (fac : A*A.transpose=R)
    (rs : ∀ i j,R i j=R j i) {κ K : ℝ} (hk : 0<κ) (hK : 0<K)
    (lo : ∀ z, κ*var z ≤ GaussianOrthant.bil R z z)
    (hi : ∀ z, GaussianOrthant.bil R z z ≤ K*var z)
    (strict : Fin k→Bool) (t : Fin k→ℝ) {H B : ℝ} (hH : 0≤H) (ht : ∀ i, |t i|≤H)
    (b1 : 1≤B) (bh : 1+H ≤ B*x) :
    let E:=ProjectedSandwich.event strict t
    let G:=gaussianBoundary A E 0
    let C:=((m:ℝ)+1)*sqrt (2+scoreConstant κ K*κ⁻¹)*sqrt (1+(k:ℝ))
    |testedQm P τ n m A E| ≤ G*(2*exp (3/2)*exp 1)*((m:ℝ)+1)^2*
      (8*(1+(k:ℝ))*C*B)^m := by
  intro E G C
  have hx0 : 0≤x := by linarith
  have g0 : 0≤G := ENNReal.toReal_nonneg
  have sc : 0≤scoreConstant κ K := by unfold scoreConstant;positivity
  have K1 : 1≤sqrt (2+scoreConstant κ K*κ⁻¹) := by
    rw [←sqrt_one];apply sqrt_le_sqrt; nlinarith [mul_nonneg sc (inv_nonneg.mpr hk.le)]
  have S1 : 1≤sqrt (1+(k:ℝ)) := by simpa only [sqrt_one] using (sqrt_le_sqrt (show (1:ℝ)≤1+k by linarith only [Nat.cast_nonneg k (α:=ℝ)]))
  have c1 : 1≤C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg m (α:=ℝ)]) K1) S1
  let V:=G*(2*exp (3/2)*exp 1)*(4*C*B)^m
  have c0 : 0≤C := by linarith
  have b0 : 0≤B := by linarith
  have v0:0≤V := by dsimp [V];positivity
  have full (w:List (Slot k)) (dm:grade degree w≤m) :
      |Qm P τ n m w*evalWord (gaussianBoundary A E) w 0|≤V := by
    let d:=grade degree w
    have ld : w.length≤d := lengthLeDegree w
    have wm:=ld.trans dm
    have H0:=labeled_face_weight A R fac rs hk hK lo hi strict t hH ht w
    rw [←weighted_count] at H0
    have Cb : ((w.length:ℝ)+1)*sqrt (2+scoreConstant κ K*κ⁻¹)*sqrt (1+(k:ℝ))≤C := by
      dsimp [C];gcongr
    have Cw : (((w.length:ℝ)+1)*sqrt (2+scoreConstant κ K*κ⁻¹)*sqrt (1+(k:ℝ)))^w.length ≤ C^d :=
      (pow_le_pow_left₀ (by positivity) Cb _).trans (pow_le_pow_right₀ c1 ld)
    have dB := pow_le_pow_left₀ (by linarith : 0≤1+H) bh d
    rw [abs_mul]
    calc
      _ ≤ |Qm P τ n m w| * ((2*exp (3/2)*G)*C^d*(B*x)^d) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply H0.trans
        apply mul_le_mul _ dB (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left Cw (by positivity)
      _ = G*(2*exp (3/2))*(C*B)^d * (x^d*|Qm P τ n m w|) := by simp only [mul_pow];ring
      _ ≤ G*(2*exp (3/2))*(C*B)^d * (exp 1*4^d) := by
        apply mul_le_mul_of_nonneg_left (q_weight P τ x n m hx0 hb w); positivity
      _ = G*(2*exp (3/2)*exp 1)*(4*C*B)^d := by simp only [mul_pow];ring
      _ ≤ V := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_right₀ _ dm
        nlinarith [one_le_mul_of_one_le_of_one_le c1 b1]
  apply (count_words m v0 full).trans_eq
  dsimp only [V]; rw [show (8:ℝ)=2*4 by norm_num];simp only [mul_pow];ring

end SelfNormalized.RareGaussian
