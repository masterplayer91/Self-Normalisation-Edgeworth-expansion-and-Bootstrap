import HD44.GJetSharp
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} [NeZero n] [NeZero p] {D : Rows p p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {q η T α M κ K β ρ δ A B C : ℝ}

variable {a t r J : ℝ} {W : Weights p C} {F : Mat p}

theorem scaled_rad (W : Weights p C) (Y : Rows n p) (I : Finset (Fin p)) :
    √(budget n 0 W Y) * rad W Y I ≤
      (I.card+1 : ℝ)*(budget n 0 W Y + ∑ j ∈ I,columnCost Y j) := by
  let V := budget n 0 W Y
  let S := V + ∑ j ∈ I,columnCost Y j
  have vn : 0 ≤ V := (budget_pos le_rfl W Y).le
  have vs : V ≤ S := le_add_of_nonneg_right (sum_nonneg fun j _ => cc_nn Y j)
  have h (j) (hj : j ∈ I) : √V * √(columnCost Y j) ≤ S := by
    have d : columnCost Y j ≤ S :=
      (single_le_sum (f:=columnCost Y) (fun i _ => cc_nn Y i) hj).trans
        (le_add_of_nonneg_left vn)
    exact (mul_le_mul (sqrt_le_sqrt vs) (sqrt_le_sqrt d)
      (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt (vn.trans vs))
  change √V * (√V + ∑ j ∈ I,√(columnCost Y j)) ≤ _ * S
  rw [mul_add,mul_self_sqrt vn,mul_sum,add_mul,one_mul,add_comm _ S]
  exact add_le_add vs ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem transfer_price (ne : I.Nonempty) (jn : 0 ≤ J) (bn : 0 ≤ B)
    (dist : |t-a| ≤ J * √(budget n 0 W Y)) (F : Mat p) (q : ℝ) :
    6 * (cover (table F q) B I * |t-a|) * rad W Y I ≤
      J * (12*B) ^ I.card * (budget n 0 W Y + ∑ j ∈ I,columnCost Y j) * joint (table F q) I := by
  have tn := joint_nn (table_nn F q) I
  have rn := rad_nn W Y I
  have h : (I.card:ℝ)+1 ≤ 2^I.card := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=I.card)))
  have pay : 6*((I.card:ℝ)+1) ≤ 12^I.card := by
    rw [show (12:ℝ)=6*2 by norm_num,mul_pow]
    exact mul_le_mul (le_self_pow₀ (by norm_num) ne.card_pos.ne') h (by positivity) (by positivity)
  let S := budget n 0 W Y + ∑ j ∈ I,columnCost Y j
  have sn : 0 ≤ S :=
    add_nonneg (budget_pos le_rfl W Y).le (sum_nonneg fun j _ => cc_nn Y j)
  have en : 0 ≤ cover (table F q) B I := mul_nonneg (pow_nonneg bn _) tn
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left dist en) (show (0 : ℝ) ≤ 6 by norm_num)) rn).trans ?_
  calc
    _ = 6 * cover (table F q) B I * J * (√(budget n 0 W Y) * rad W Y I) := by ring
    _ ≤ 6 * cover (table F q) B I * J * (((I.card:ℝ)+1)*S) :=
      mul_le_mul_of_nonneg_left (scaled_rad W Y I) (by positivity)
    _ = 6*((I.card:ℝ)+1) * (J * B^I.card * S * joint (table F q) I) := by unfold cover; ring
    _ ≤ 12^I.card * (J * B^I.card * S * joint (table F q) I) :=
      mul_le_mul_of_nonneg_right pay (by positivity)
    _ = _ := by rw [mul_pow]; unfold S; ring

theorem transfer_of_tensors (en : Energy Y) (ha : Central n (trim Y) q η T a)
    (ht : Central n (trim Y) q η T t) (hi : I.card ≤ order n p) (ne : I.Nonempty)
    (jn : 0 ≤ J) (bn : 0 ≤ B) (dist : |t-a| ≤ J * √(budget n 0 W Y))
    (u : ControlledTensor W I (cover (table F q) B I * |t-a|)
      (fun z => fit4 Y q t r I z - fit4 Y q a r I z) single4)
    (v : ControlledTensor W I (cover (table F q) B I * |t-a|)
      (fun z => fit6 Y q t I z - fit6 Y q a I z) paired6) :
    |fitJet Y q t r I - fitJet Y q a r I| ≤
      J * (12*B) ^ I.card * (budget n 0 W Y + ∑ j ∈ I,columnCost Y j) * joint (table F q) I := by
  have h₄ := sharp_tensor u en
  have h₆ := sharp_tensor v en
  simp only [sub_mul,sum_sub_distrib] at h₄ h₆
  rw [fit_tensor ht hi r,fit_tensor ha hi r,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add h₄ h₆).trans
    ((le_of_eq ?_).trans (transfer_price ne jn bn dist F q)))
  ring

end HD44.Six.Counts.SparseRank.Tilt.Jet
