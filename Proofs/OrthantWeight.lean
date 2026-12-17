import OrthantMass

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix
open scoped BigOperators
open SelfNormalized.Occupancy SelfNormalized.Specification
variable {k : ℕ}

def scoreConstant (κ K : ℝ) := 2+2*κ⁻¹+|log (sqrt (π/(K⁻¹/2)))|

theorem log_orthant_bound (A R : Mat k) (fac : A*A.transpose=R)
    (rs : ∀ i j,R i j=R j i) {κ K : ℝ} (hk : 0<κ) (hK : 0<K)
    (lo : ∀ z, κ*var z ≤ GaussianOrthant.bil R z z)
    (hi : ∀ z, GaussianOrthant.bil R z z ≤ K*var z)
    (strict : Fin k→Bool) (t : Fin k→ℝ) {H : ℝ} (hH : 0≤H) (ht : ∀ i, |t i|≤H) :
    let P := gaussianBoundary A (ProjectedSandwich.event strict t) 0
    0<P ∧ 2-log P ≤ scoreConstant κ K*(1+(k:ℝ))*(1+H)^2 := by
  intro P
  let c := sqrt (π/(K⁻¹/2))
  have cp : 0<c := by dsimp [c];positivity
  have g := orthant_lower A R fac rs hk hK lo hi strict t hH ht
  change _/c^k ≤ P at g
  have pp : 0 < P := lt_of_lt_of_le (by positivity) g
  refine ⟨pp,?_⟩
  have a := log_le_log (by positivity) g
  rw [log_div (exp_pos _).ne' (pow_ne_zero _ cp.ne'),log_exp,log_pow] at a
  have b1 : (H+2)^2≤4*(1+H)^2 := by nlinarith [sq_nonneg H]
  have k0 : 0≤(k:ℝ) := by positivity
  have wk := mul_nonneg (inv_nonneg.mpr hk.le) k0
  have b2 := mul_le_mul_of_nonneg_left b1 wk
  have b3 := mul_le_mul_of_nonneg_left (le_abs_self (log c)) k0
  have h1 : 1≤(1+H)^2 := by nlinarith [sq_nonneg H]
  have b4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg k0 (abs_nonneg (log c)))
  have sc : 0≤scoreConstant κ K := by unfold scoreConstant; positivity
  have uu := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 1+k by linarith)
    (mul_nonneg (show 0≤ 2*κ⁻¹+|log c| by positivity) (sq_nonneg (1+H)))
  have ud := mul_le_mul_of_nonneg_left h1 (show 0≤2*(1+(k:ℝ)) by positivity)
  change _ ≤ (2+2*κ⁻¹+|log c|)*(1+(k:ℝ))*(1+H)^2
  nlinarith only [a,b2,b3,b4,uu,ud,k0]

/-- The bound for one ordered physical derivative now uses only the spectral
constants, the number of faces, and the largest absolute face threshold. -/
theorem labeled_face_weight (A R : Mat k) (fac : A*A.transpose=R)
    (rs : ∀ i j,R i j=R j i) {κ K : ℝ} (hk : 0<κ) (hK : 0<K)
    (lo : ∀ z, κ*var z ≤ GaussianOrthant.bil R z z)
    (hi : ∀ z, GaussianOrthant.bil R z z ≤ K*var z)
    (strict : Fin k→Bool) (t : Fin k→ℝ) {H : ℝ} (hH : 0≤H) (ht : ∀ i, |t i|≤H)
    (w : List (Slot k)) :
    let E := ProjectedSandwich.event strict t
    let P := gaussianBoundary A E 0
    |evalWord (gaussianBoundary A E) w 0| ≤ (2*exp (3/2)*P) *
      (((w.length:ℝ)+1)*sqrt (2+scoreConstant κ K*κ⁻¹)*sqrt (1+(k:ℝ)))^w.length *
      (1+H)^(w.length+scatterCount w) := by
  intro E P
  obtain ⟨pp,lg⟩:=log_orthant_bound A R fac rs hk hK lo hi strict t hH ht
  change 0<P at pp
  change 2-log P ≤ _ at lg
  have sc : 0≤scoreConstant κ K := by unfold scoreConstant;positivity
  have k0 : 0≤(k:ℝ) := by positivity
  have h1 : 1≤(1+H)^2 := by nlinarith [sq_nonneg H]
  have kk : 1 ≤ (1+(k:ℝ))*(1+H)^2 := one_le_mul_of_one_le_of_one_le (by linarith) h1
  have rn : 2+(2-log P)*κ⁻¹ ≤ (2+scoreConstant κ K*κ⁻¹)*(1+(k:ℝ))*(1+H)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right lg (inv_nonneg.mpr hk.le),kk]
  have sqb := Real.sqrt_le_sqrt rn
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by linarith : 0≤1+H)] at sqb
  apply (rare_orthant_derivatives A R fac rs hk hK lo hi strict t hH ht w).trans
  calc
    _ ≤ (2*exp (3/2)*P) * (((w.length:ℝ)+1)*
      (sqrt (2+scoreConstant κ K*κ⁻¹)*sqrt (1+(k:ℝ))*(1+H)))^w.length *
        (1+H)^scatterCount w := by gcongr
    _ = _ := by simp only [pow_add,mul_pow];ring

end SelfNormalized.RareGaussian
