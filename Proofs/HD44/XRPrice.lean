import HD44.XRBound
import HD44.XRGraded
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


open Uniform.Cubic.Weighted (unitCost)
namespace Row

variable {k D r e u : ℝ}
def price (M H : ℝ) :=
  max 128 (max M (max (exp 1) (max (unitCost 0) (128*384*(rowCost M*H)^3))))

theorem bill_control (mn : 0 ≤ M) (hp : 1 ≤ H) (ko : 1 ≤ k)
    (hh : (32*H)^2 ≤ Dsize n p) :
    let V := price M H * exp (k/4)
    let r := rowCost M * (H*k) * mu n p
    let e := 8 * (H*k) * cap n p
    128 ≤ V ∧ M ≤ V ∧ exp 1 ≤ V ∧ unitCost e ≤ V ∧ H*k ≤ V ∧
      128*((n:ℝ)*r^3) ≤ V*eps n p := by
  intro V r e
  let U := rowCost M * H
  have bp : 128 ≤ price M H := le_max_left ..
  have mb : M ≤ price M H := (le_max_left ..).trans (le_max_right ..)
  have eb : exp 1 ≤ price M H :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have ub : unitCost 0 ≤ price M H :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have pb : 128*384*U^3 ≤ price M H :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have ku : 1 ≤ exp (k/4) := one_le_exp (by linarith)
  have bv : price M H ≤ V := le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 128).trans bp) ku
  have kn := zero_lt_one.trans_le ko
  have L : U * k ≤ U^3*k^3 := by
    have a : 1 ≤ U := one_le_mul_of_one_le_of_one_le (rowCost_one mn) hp
    exact mul_le_mul (le_self_pow₀ a (by decide)) (le_self_pow₀ ko (by decide))
      kn.le (zero_le_one.trans (one_le_pow₀ a))
  have T : k^3 ≤ 384*exp (k/4) := by
    have h := pow_div_factorial_le_exp (k/4) (by positivity) 3
    norm_num [Nat.factorial] at h
    linarith only [h]
  have main : 128*(U^3*k^3) ≤ V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right pb (exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_left T (by
      have a : 1 ≤ U := one_le_mul_of_one_le_of_one_le (rowCost_one mn) hp
      positivity : 0 ≤ U^3)]
  refine ⟨bp.trans bv,mb.trans bv,eb.trans bv,?_,?_,?_⟩
  · have cp := cap_pos n p
    have c : 32*H*cap n p ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow,one_pow,mul_comm]
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (Osc.Cubic.mu_cut n p)
    have ek : e ≤ k/4 := by
      unfold e
      linarith only [mul_le_mul_of_nonneg_right c kn.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ub (exp_pos _).le)
    unfold unitCost Uniform.Cubic.Weighted.price Uniform.Cubic.Weighted.rowConstant
    rw [exp_zero,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add
      (le_mul_of_one_le_right (by positivity) ku) (by simpa only [one_mul] using exp_le_exp.mpr ek))
      (le_mul_of_one_le_right (by positivity) ku)
  · have hn := zero_lt_one.trans_le hp
    have hu : H ≤ U := le_mul_of_one_le_left hn.le (rowCost_one mn)
    have lo := (mul_le_mul_of_nonneg_right hu kn.le).trans L
    linarith only [main,lo,mul_pos hn kn]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right main eps_pos.le)
    change 128*((n:ℝ)*(rowCost M*(H*k)*mu n p)^3) ≤ 128*((rowCost M*H)^3*k^3)*((n:ℝ)*mu n p^3)
    exact le_of_eq (by ring)

theorem small_bill (M H : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ k : ℕ, k ≤ order n p →
      3 ≤ Dsize n p ∧ (32*H)^2 ≤ Dsize n p ∧
      price M H * exp ((k:ℝ)/4) * eps n p ≤ 1/8 := by
  let B := price M H
  let Z := max 2 (max ((32*H)^2) (2*log (8*B)))
  refine ⟨exp (-Z)^4,by positivity,?_⟩
  intro n p _ _ rate k ko
  have l := Uniform.Cubic.cutoff_log rate
  have a : 2 ≤ logInv n p := (le_max_left ..).trans l.le
  obtain ⟨_,kl,_,_⟩ := Uniform.Cubic.small_order a ko
  have dl := (Uniform.Cubic.log_dim_room (n:=n) (p:=p)).2
  have h : (32*H)^2 ≤ logInv n p := (le_max_left ..).trans ((le_max_right ..).trans l.le)
  have c : 2*log (8*B) ≤ logInv n p := (le_max_right ..).trans ((le_max_right ..).trans l.le)
  refine ⟨by linarith only [a,dl],by linarith only [a,dl,h],?_⟩
  have bp : 128 ≤ B := le_max_left ..
  have bn : 0 < B := by linarith
  have z := exp_le_exp.mpr (show log (8*B) + ((k:ℝ)/4) + log (eps n p) ≤ 0 by
    unfold logInv at c kl
    linarith only [c,kl])
  rw [exp_add,exp_add,exp_log (by positivity),exp_log eps_pos,exp_zero] at z
  change B * _ * _ ≤ _
  linarith only [z]
end Row

end HD44.Six.Counts.SparseRank.Pop
