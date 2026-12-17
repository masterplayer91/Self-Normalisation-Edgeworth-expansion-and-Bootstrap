import SelfNormalized.Section834Trials
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000
variable [NeZero p] {s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

variable {r R C δ : ℝ} {ω : Fin p → ℝ} {I : Finset (Fin p)}
omit [NeZero p] in
theorem paid_ge (kn : 0 ≤ K) (rn : 0 ≤ r) (j : Fin p) :
    0 ≤ paid K r (fun v => v j) x := by
  apply sub_nonneg.mpr
  exact one_le_exp_iff.mpr (mul_nonneg kn (sum_nonneg (fun _ _ => le_min zero_le_one (by positivity))))

omit [NeZero p] in
/-- The loss from *all* discarded columns at one fit. Take y=x or
y=draw x w. The assumption is the individual scalar tail inequality
(17), not a bound on a maximum. The bill uses only the original rows. -/
theorem discarded_sum (x y : Rows n p) (ν : ProbabilityMeasure ℝ) (l : ℝ)
    (kp : 0 < K) (rn : 0 ≤ r) (rp : 0 ≤ R) (cn : 0 ≤ C)
    (dp : 0 < δ) (du : δ ≤ 1) (ow : ∀ j, (1:ℝ)/p ≤ ω j)
    (fail : ∀ j ∈ Iᶜ, δ ≤ r*∑ i, (x i j)^4)
    (tail : ∀ j ∈ Iᶜ, (sample ν n).real {w | l < component (draw y w) j} ≤
       C*((1:ℝ)/p)*exp (K*∑ i, min 1 (r*(x i j)^4))) :
    (∑ j ∈ Iᶜ, (sample ν n).real {w | l < component (draw y w) j}) ≤
      (C*(1+1/(K*δ)))*bill R K r ω x := by
  have nn (j : Fin p) : 0 ≤ ω j := le_trans (by positivity) (ow j)
  have col (j : Fin p) : 0 ≤ column K r (fun v => v j) x := by
    unfold column
    exact add_nonneg (by positivity) (paid_ge kp.le rn j)
  let H := C*(1+1/(K*δ))
  have hn : 0 ≤ H := by unfold H;positivity
  have piece (j : Fin p) (hj : j ∈ Iᶜ) :
      (sample ν n).real {w | l < component (draw y w) j} ≤
        H*(ω j * column K r (fun v => v j) x) := by
    have th := split_cap_fee kp.le rn (fun i => x i j) dp du
      (by rw [←mul_sum]; exact fail j hj) kp
    refine (tail j hj).trans ?_
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (ow j) cn) th
      (by positivity) (mul_nonneg cn (nn j))) ?_
    have sm : paid K r (fun v => v j) x ≤ column K r (fun v => v j) x :=
      le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sm (nn j)) hn)
    unfold paid H
    exact le_of_eq (by ring)
  refine (sum_le_sum piece).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (nn j) (col j))).trans
      (le_add_of_nonneg_left rp)) hn

#print axioms discarded_sum
end OrdinaryWildThreeHalves.Calibration.Endpoints
