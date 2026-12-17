import HD44.CubicAtoms
import HD44.OrderCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p} {M : ℝ}

def columnPrice (M : ℝ) := 16 * coeffM M ^ 2

theorem columnPrice_two (mn : 0 ≤ M) : 2 ≤ columnPrice M := by
  unfold columnPrice
  linarith only [one_le_pow₀ (cm mn) (n:=2)]

theorem columnPrice_one (mn : 0 ≤ M) : 1 ≤ columnPrice M :=
  (by norm_num : (1:ℝ) ≤ 2).trans (columnPrice_two mn)

private theorem cube_point (n p : ℕ) [NeZero n] [NeZero p] (a : ℝ) :
    (mu n p * |core (HD44.Six.cutoff n p) a|)^3 ≤
    mu n p^3 + mu n p^3 * (core (Hcore n p) a)^4 +
      mu n p^2 * extraSq (Hcore n p) (HD44.Six.cutoff n p) a := by
  have mp := mu_pos (n:=n) (p:=p)
  by_cases high : HD44.Six.cutoff n p < |a|
  · rw [show core (HD44.Six.cutoff n p) a = 0 from if_pos high]
    simp [extraSq, not_le.mpr high]
    positivity
  by_cases low : Hcore n p < |a|
  · have u : mu n p * HD44.Six.cutoff n p ≤ 1 := by
      nlinarith [Osc.Cubic.mu_cut n p, le_mul_of_one_le_right
        (sq_nonneg (mu n p * HD44.Six.cutoff n p)) (size_lb (n:=n) (p:=p))]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (not_lt.mp high) mp.le |>.trans u)
      (sq_nonneg (mu n p * |a|))
    rw [mul_pow, sq_abs, mul_one] at h
    simp only [core,high,if_false,low,if_true,extraSq,not_lt.mp high,and_self]
    rw [pow_succ, mul_pow, sq_abs]
    exact h.trans (le_add_of_nonneg_left (by positivity))
  simp only [core,low,high,if_false,extraSq,false_and,mul_zero,add_zero,mul_pow]
  have t : |a|^3 ≤ 1+a^4 := by
    rcases le_total |a| 1 with h|h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    have e := pow_le_pow_right₀ h (by decide : 3 ≤ 4)
    rw [Even.pow_abs (by decide : Even 4)] at e
    exact e.trans (le_add_of_nonneg_left zero_le_one)
  linarith only [mul_le_mul_of_nonneg_left t (pow_nonneg mp.le 3)]

private theorem row_split (reg : Regular P M Y) (j : Fin p) :
    (∑ i,(mu n p * |trim Y i j|)^3) ≤ 2 * coeffM M * eps n p + bigSquares Y j := by
  have u := sum_le_sum (s:=univ) fun i _ => cube_point n p (Y i j)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,extra_id,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at u
  have r := mul_le_mul_of_nonneg_left (reg.reg.2.1 j) (mu_pos (n:=n) (p:=p)).le
  rw [coreBound,←mu_sq] at r
  have m := le_mul_of_one_le_left (eps_pos (n:=n) (p:=p)).le (cm reg.mn)
  unfold coeffM eps at m
  unfold trim coeffM eps
  linarith only [u,r,m]

private theorem row_fee (Y : Rows n p) (j : Fin p) :
    Dsize n p^3 * (∑ i,(mu n p * |trim Y i j|)^6) ≤ columnCost Y j := by
  simpa only [Correction.z,mul_pow,Even.pow_abs (by decide : Even 6)] using sixth Y j

theorem row_six (mn : 0 ≤ M) (_reg : Regular P M Y) (j : Fin p) :
    (∑ i,(mu n p * |trim Y i j|)^6) ≤ columnPrice M * columnCost Y j := by
  apply le_trans _ (le_mul_of_one_le_left (cc_nn Y j) (columnPrice_one mn))
  exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ size_lb)).trans (row_fee Y j)

theorem row_cap (mn : 0 ≤ M) (reg : Regular P M Y) (j : Fin p) :
    (∑ i,(mu n p * |trim Y i j|)^3) ≤ columnPrice M := by
  have v := (radius_small reg j).trans reg.width
  unfold Correction.radius at v
  exact (row_split reg j).trans ((show _ ≤ (2:ℝ) by
    linarith only [v,big_nn Y j]).trans (columnPrice_two mn))

theorem row_cubic (mn : 0 ≤ M) (reg : Regular P M Y) (j : Fin p) :
    (∑ i,(mu n p * |trim Y i j|)^3)^4 ≤ columnPrice M * columnCost Y j := by
  let d (i : Fin n) := mu n p * |trim Y i j|
  let S := ∑ i,d i^3
  have sp : 0 ≤ S := by
    have mp := mu_pos (n:=n) (p:=p)
    unfold S d
    positivity
  change S^4 ≤ _
  by_cases h : S ≤ 4 * coeffM M * eps n p
  · have z := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => d i^3)
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ←pow_mul] at z
    calc
      _ = S^2 * S^2 := by ring
      _ ≤ (4 * coeffM M * eps n p)^2 * (n * ∑ i,d i^6) :=
        mul_le_mul (pow_le_pow_left₀ sp h 2) z (sq_nonneg S) (sq_nonneg _)
      _ = columnPrice M * (Dsize n p^3 * ∑ i,d i^6) := by
        rw [← Uniform.Cubic.scale_sq]
        unfold columnPrice
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (row_fee Y j) (zero_le_one.trans (columnPrice_one mn))
  · have cut : S ≤ 2 * coeffM M * eps n p + bigSquares Y j := row_split reg j
    have b : S ≤ 2 * bigSquares Y j := by linarith only [h,cut]
    have c := zero_le_one.trans (cm mn)
    have e : bigSquares Y j ≤ 1 :=
      (le_add_of_nonneg_left (mul_nonneg c eps_pos.le)).trans ((radius_small reg j).trans reg.width)
    have f : bigSquares Y j ^ 4 ≤ coeffM M ^ 2 * columnCost Y j := by
      have t := one_le_mul_of_one_le_of_one_le (size_lb (n:=n) (p:=p)) (one_le_pow₀ (n:=2) reg.lg)
      rw [show bigSquares Y j ^ 4 = bigSquares Y j * bigSquares Y j ^ 3 by ring]
      exact (mul_le_mul_of_nonneg_right (e.trans t)
        (pow_nonneg (big_nn Y j) 3)).trans (tail_bounds reg.reg reg.rs j).2
    unfold columnPrice
    linarith only [pow_le_pow_left₀ sp b 4,f]

theorem const_cubic (n p : ℕ) [NeZero n] [NeZero p] (mn : 0 ≤ M) :
    (∑ _ : Fin n,mu n p^3)^4 ≤ columnPrice M * goalRate n p := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← rate_eq]
  exact le_mul_of_one_le_left (by positivity) (columnPrice_one mn)

theorem const_six (n p : ℕ) [NeZero n] [NeZero p] (mn : 0 ≤ M) :
    (∑ _ : Fin n,mu n p^6) ≤ columnPrice M * goalRate n p := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans _ (le_mul_of_one_le_left goal_pos.le (columnPrice_one mn))
  have h : 0 ≤ (n:ℝ)*mu n p^6 := by positivity
  refine (le_mul_of_one_le_right h (one_le_pow₀ (size_lb (n:=n) (p:=p)) (n:=3))).trans_eq ?_
  rw [←rate_eq,eps,←mu_sq]
  ring

theorem const_cap (n p : ℕ) [NeZero n] [NeZero p] (mn : 0 ≤ M) (rs : goalRate n p < 1) :
    (∑ _ : Fin n,mu n p^3) ≤ columnPrice M := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←rate_eq] at rs
  exact le_trans (le_of_not_gt fun he => (not_le_of_gt rs) (one_le_pow₀ he.le))
    (columnPrice_one mn)

end HD44.Six.Counts.SparseRank.Tiles
