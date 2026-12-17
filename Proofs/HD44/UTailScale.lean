import HD44.UTailMGF
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log small_order)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Fin p → Cubic p}
variable {G B A L R t u : ℝ} {d : Cubic p} {j : Fin p}

def tailU (n p k : ℕ) (B : ℝ) := (k:ℝ)*Dsize n p/(4*B)

theorem tailU_pos (bp : 1 ≤ B) (kp : 1 ≤ (k:ℝ)) : 0 < tailU n p k B := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  unfold tailU
  exact div_pos (mul_pos (zero_lt_one.trans_le kp) dp) (by linarith)

theorem tailU_cap (sc : d.Scale n P j B) (lg : 2 ≤ logInv n p) (ko : k ≤ order n p)
    (ht : |t| = tailU n p k B) (r : Fin d.count) (x : Vec p) :
    |t*d.row n r x| ≤ logInv n p := by
  have bp := zero_lt_one.trans_le sc.one
  have kl := (small_order lg ko).2.1
  rw [abs_mul,ht,tailU,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*B)).mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sc.bound r x) (Nat.cast_nonneg k)).trans
    (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 4*logInv n p by linarith) bp.le |>.trans_eq
      (by ring))

private lemma exp_log_mul (lg : 2 ≤ logInv n p) (ko : k ≤ order n p) :
    (1+exp (logInv n p))*eps n p^2*(k:ℝ) ≤ 4 := by
  have ep := eps_pos (n:=n) (p:=p)
  obtain ⟨_,kl,_,eu⟩ := small_order lg ko
  have kl' : (k:ℝ) ≤ 2*exp (logInv n p) := by
    linarith only [kl,add_one_le_exp (logInv n p)]
  rw [logInv,exp_neg,exp_log ep] at kl' ⊢
  refine (mul_le_mul_of_nonneg_left kl' (by positivity :
    0 ≤ (1+(eps n p)⁻¹)*eps n p^2)).trans ?_
  calc
    _ = 2*(1+eps n p) := by field_simp; ring
    _ ≤ 4 := by linarith only [eu]

/-- The Taylor correction stays proportional to k times the logarithmic
dimension even after multiplying the one-row bound by n. -/
theorem tailU_bill (bp : 1 ≤ B) (lg : 2 ≤ logInv n p)
    (ko : k ≤ order n p) (ht : |t| = tailU n p k B) :
    (n:ℝ)*((1+exp (logInv n p))*(t^2*((1+B)*(mu n p ^ 2)^2))) ≤
      4*(1+B)*((k:ℝ)*Dsize n p) := by
  have bp' := zero_lt_one.trans_le bp
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have w : t^2 ≤ ((k:ℝ)*Dsize n p)^2 := by
    rw [←sq_abs,ht,tailU]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) (by linarith)) 2
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (by positivity :
      0 ≤ (1+B)*(mu n p ^ 2)^2)) (by positivity : 0 ≤ 1+exp (logInv n p)))
    (Nat.cast_nonneg n)).trans ?_
  have a := mul_le_mul_of_nonneg_right (exp_log_mul lg ko)
    (show 0 ≤ (1+B)*((k:ℝ)*Dsize n p) by positivity)
  refine le_trans ?_ (a.trans_eq (by ring))
  rw [eps,←mu_sq]
  ring_nf
  exact le_rfl

end HD44.Six.Osc.Retain
