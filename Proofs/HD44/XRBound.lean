import HD44.XRSigma
import HD44.XRBias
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


open TrialPoly (Coord covar)

theorem quadSigma_bound (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : ∑ i, ‖a i‖ ≤ H) :
    n * ‖(∫ x, raw n a x^2/2 ∂(P:Measure (Vec p))) - quadSigma P n a‖ ≤
      H^2 * (goalRate n p * (4*M)) := by
  rw [quadSigma_eq]
  apply sigmaErr_bound n mn mom
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ ∑ i, ‖a i‖) ha 2)
  rw [Fintype.sum_prod_type,sq,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [norm_div,Complex.norm_ofNat,norm_mul]
  exact div_le_self (by positivity) (by norm_num)

theorem markSigma_bound (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (hb : ∑ i, ‖b i‖ ≤ B) :
    n * ‖(∫ x, rawMark n b 2 x ∂(P:Measure (Vec p))) - markSigma P n b‖ ≤
      B * (goalRate n p * (4*M)) := by
  rw [markSigma_eq]
  apply sigmaErr_bound n mn mom
  refine le_trans ?_ hb
  rw [←Equiv.sum_comp (encode (p:=p)).symm (fun s => ‖b s‖)]
  simp only [SlotCode,Fintype.sum_sum_type,encode,Equiv.coe_fn_symm_mk,covar]
  exact le_add_of_nonneg_right (by positivity)

theorem mark_second_one (P : RowLaw p) (n : ℕ) [NeZero n] (dp : 3 ≤ Dsize n p)
    (hb : ∑ i, ‖b i‖ ≤ 3) :
    ‖∫ x, rawMark n b 2 x ∂(P:Measure (Vec p))‖ ≤ 1 := by
  suffices h : ∀ x, ‖rawMark n b 2 x‖ ≤ 1 by
    exact (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ h)).trans_eq
      (by rw [integral_const,measureReal_univ_eq_one,one_smul])
  intro x
  refine (norm_sum_le _ _).trans ?_
  have e : Dsize n p * cap n p ^ 2 = 1 := (mul_comm _ _).trans (Osc.Cubic.mu_cut n p)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hb.trans dp)
    (sq_nonneg (cap n p))).trans_eq e)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [h] using rawSlot_cap n i x) (norm_nonneg _)
  · rw [norm_zero]
    positivity

end HD44.Six.Counts.SparseRank.Pop
