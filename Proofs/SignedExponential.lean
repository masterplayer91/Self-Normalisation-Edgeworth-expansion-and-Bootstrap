import AdaptiveLog
noncomputable section
open Complex MeasureTheory Metric
open scoped BigOperators
namespace SelfNormalized.ProjectionDisk

/-- Exponentiation of the true iid row with its signed linear correction.
The real Gaussian factor is retained and supplies Fourier damping. -/
theorem iid_signed_exponential (n:ℕ) (row G K:ℂ) (nz:row≠0) {η:ℝ}
    (er:‖(n:ℂ)*Complex.log row-(G+K)‖≤η) (η1:η≤1) (k1:‖K‖≤1) :
    ‖row^n-Complex.exp G*(1+K)‖≤Real.exp G.re*(2*Real.exp 1*η+‖K‖^2) :=by
  let d:=(n:ℂ)*Complex.log row-(G+K)
  have d1:‖d‖≤1:=er.trans η1
  have ep:row^n=Complex.exp G*(Complex.exp K*Complex.exp d):=by
    rw [←Complex.exp_add,←Complex.exp_add,show G+(K+d)=(n:ℂ)*Complex.log row by dsimp [d];ring,
      Complex.exp_nat_mul,Complex.exp_log nz]
  have eq:Complex.exp K*Complex.exp d-(1+K) =
    Complex.exp K*(Complex.exp d-1)+(Complex.exp K-1-K):=by ring
  have nk:‖Complex.exp K‖≤Real.exp 1:=by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans k1)
  have de:‖Complex.exp d-1‖≤2*η:=(Complex.norm_exp_sub_one_le d1).trans (mul_le_mul_of_nonneg_left er (by norm_num))
  rw [ep,←mul_sub,norm_mul,Complex.norm_exp,eq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le ..).trans
  rw [norm_mul]
  have add:=add_le_add (mul_le_mul nk de (norm_nonneg _) (Real.exp_pos _).le) (Complex.norm_exp_sub_one_sub_id_le k1)
  linarith only [add]

/-- Scaling the row-log bound does not create any imaginary-frequency
prefactor in the Gaussian damping. -/
theorem adaptive_row_nfold (n:ℕ) (row B G K:ℂ) (nz:row≠0) {T:ℝ}
    (matchG:(n:ℂ)*B=G+K) (lb:‖Complex.log row-B‖≤T)
    (little:(n:ℝ)*T≤1) (k1:‖K‖≤1):
    ‖row^n-Complex.exp G*(1+K)‖≤Real.exp G.re*(2*Real.exp 1*((n:ℝ)*T)+‖K‖^2) :=by
  apply iid_signed_exponential n row G K nz _ little k1
  rw [←matchG,←mul_sub,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg n)
end SelfNormalized.ProjectionDisk
