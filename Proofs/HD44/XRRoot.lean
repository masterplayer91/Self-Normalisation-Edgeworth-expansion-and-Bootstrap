import HD44.XRScaled
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


def root6 (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) :=
  (1+credit a b x)^((1:ℝ)/6)

theorem root6_one (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) : 1 ≤ root6 a b x :=
  one_le_rpow (le_add_of_nonneg_right (credit_nonneg a b x)) (by norm_num)

theorem root6_pow (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) :
    root6 a b x ^ 6 = 1 + credit a b x := by
  have hn := credit_nonneg a b x
  rw [root6,←Real.rpow_mul_natCast (by positivity)]
  norm_num

def rootBound (M : ℝ) (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) :=
  (6+5*M) * root6 a b x

theorem rootBound_one (mn : 0 ≤ M) (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) :
    1 ≤ rootBound M a b x :=
  one_le_mul_of_one_le_of_one_le (by linarith) (root6_one ..)

theorem rootBound_moment (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1) :
    Integrable (fun x => rootBound M a b x^6) (P:Measure (Vec p)) ∧
    (∫ x, rootBound M a b x^6 ∂(P:Measure (Vec p))) ≤ rowCost M^6 := by
  obtain ⟨ci,cw⟩ := credit_moment mn mom ha hb
  simp only [rootBound,mul_pow,root6_pow]
  refine ⟨((integrable_const _).add ci).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) ci,integral_const,
    measureReal_univ_eq_one,one_smul,rowCost,pow_two,mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((show 1+(∫ x, credit a b x ∂(P : Measure (Vec p))) ≤ 6+5*M by linarith only [cw]).trans
      (le_self_pow₀ (by linarith) (by decide))) (by positivity)

theorem scaled_control (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1)
    (dp : 1 ≤ d) (du : d ≤ 6) {f : Vec p → ℂ}
    (bd : ∀ x B, 0 ≤ B → ‖f x‖ * B^(6-d) ≤ mu n p^d * (B^6 + credit a b x)) (x : Vec p) :
    ‖f x‖ + ‖∫ y, f y ∂(P : Measure (Vec p))‖ ≤ (mu n p * rootBound M a b x)^d := by
  have mp := mu_pos (n:=n) (p:=p)
  have o := root6_one a b x
  have rp := zero_lt_one.trans_le o
  have z : ‖f x‖ ≤ mu n p^d * (2 * (root6 a b x)^d) := by
    apply le_of_mul_le_mul_right _ (pow_pos rp (6-d))
    apply (bd x _ rp.le).trans
    rw [mul_assoc,mul_assoc,←pow_add,Nat.add_sub_of_le du]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [root6_pow a b x]
  obtain ⟨ci,cw⟩ := credit_moment mn mom ha hb
  have h : ‖∫ y, f y ∂(P:Measure (Vec p))‖ ≤ mu n p^d * (1+5*M) := by
    refine (norm_integral_le_of_norm_le (((integrable_const (1:ℝ)).add ci).const_mul (mu n p^d))
      (ae_of_all _ fun y => by simpa using bd y 1 zero_le_one)).trans ?_
    rw [integral_const_mul,integral_add' (integrable_const _) ci,integral_const,
      measureReal_univ_eq_one,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl cw) (by positivity)
  apply (add_le_add z h).trans
  rw [←mul_add,rootBound,mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have po : 1 ≤ root6 a b x ^ d := one_le_pow₀ o
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (show 1 ≤ 6+5*M by linarith) (show d ≠ 0 by omega)) (pow_nonneg rp.le _))
  nlinarith only [mul_le_mul_of_nonneg_left po mn,po]

end HD44.Six.Counts.SparseRank.Pop
