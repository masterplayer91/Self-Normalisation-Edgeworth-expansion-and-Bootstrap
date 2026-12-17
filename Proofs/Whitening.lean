import FaceDerivative

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix
open scoped BigOperators Matrix
open SelfNormalized.Occupancy
variable {k : ℕ}
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
def white (A R : Mat k) := A.transpose * R⁻¹

theorem whiten_covariance (A R : Mat k) (fac : A*A.transpose=R)
    (rs : ∀ i j,R i j=R j i) {κ K : ℝ} (hk : 0<κ) (hK : 0<K)
    (lo : ∀ z, κ*var z ≤ GaussianOrthant.bil R z z)
    (hi : ∀ z, GaussianOrthant.bil R z z ≤ K*var z) :
    A*white A R=1 ∧ ∀ x : Fin k→ℝ, var ((white A R).mulVec x) ≤ κ⁻¹*var x := by
  obtain ⟨iv,sy,_,bd⟩:=GaussianOrthant.covariance_precision_bounds R rs hk hK lo hi
  have symm : R⁻¹.transpose = R⁻¹ := by ext i j; exact sy j i
  have ri : R * R⁻¹=1 := mul_eq_one_comm.mp iv
  have wh : A*white A R=1 := by rw [white,←mul_assoc,fac,ri]
  have sq : (white A R).transpose*(white A R)=R⁻¹ := by
    rw [white, Matrix.transpose_mul, Matrix.transpose_transpose, symm, mul_assoc,
      ←mul_assoc A,fac,ri,mul_one]
  refine ⟨wh,fun x=> ?_⟩
  calc
    var ((white A R).mulVec x) = dotProduct ((white A R).mulVec x) ((white A R).mulVec x) := by
      simp only [var,dotProduct,pow_two]
    _ = dotProduct x (((white A R).transpose*(white A R)).mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = GaussianOrthant.bil (R⁻¹ : Mat k) x x := by
      rw [sq]; simp [GaussianOrthant.bil,Matrix.mulVec,dotProduct,Finset.mul_sum]
    _ ≤ _ := bd x

end SelfNormalized.RareGaussian
