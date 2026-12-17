import HD44.CubicFirst
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

variable {l : Fin n}

def regularCost (B T : ℝ) := 3 * (large B T+B)^2
def reserveCost (B T : ℝ) := 3 * (4*B)^2 * ((1+2*exp (2*T))*B^2)
def price (B T : ℝ) := 2 + (regularCost B T * (exp (2*T) * (B * factorPrice B T)) +
    2*reserveCost B T)

theorem weight_cap (j : Fin p) (T : ℝ) (v : Vec p) :
    lowWeight n T j v ≤ (1+2*exp (2*T))*n := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have u : √(n:ℝ) ≤ n := by rw [Real.sqrt_le_iff];exact ⟨by positivity,by nlinarith⟩
  have h : ampRow n j v ≤ n :=
    (cap_core (cut_pos (n:=n) (p:=p)).le (v j)).trans
      ((div_le_self (sqrt_nonneg _) size_lb).trans u)
  unfold lowWeight
  linarith only [h,mul_le_mul_of_nonneg_left np (exp_nonneg (2*T))]

theorem fee_two (bn : 0 ≤ B) (T : ℝ) : 2 ≤ price B T := by
  unfold price regularCost factorPrice reserveCost
  exact le_add_of_nonneg_right (by positivity)

def invoice (d : Cubic p) (n : ℕ) (B T : ℝ) (j : Fin p) (l : Fin n) (x : Rows n p) :=
  (regularCost B T * (lowWeight n T j (x l) * d.priceRow n (x l)) +
    (d.exceptional n B T).indicator (fun _ => reserveCost B T * (n:ℝ)^3) x) / √(Dsize n p)

theorem fee_nn (d : Cubic p) (j : Fin p) (T : ℝ) (v : Vec p) :
    0 ≤ lowWeight n T j v * d.priceRow n v := by
  unfold lowWeight ampRow priceRow
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

include sc

theorem price_cap (v : Vec p) : d.priceRow n v ≤ B^2 := by
  have bn := zero_le_one.trans sc.one
  unfold priceRow
  have a := sum_le_sum (s:=univ) fun r _ => mul_le_mul_of_nonneg_left (cap sc r v) (abs_nonneg (d.w r))
  rw [←sum_mul] at a
  exact a.trans ((mul_le_mul_of_nonneg_right sc.ad.1 bn).trans_eq (sq _).symm)

theorem sensitive_bound (tn : 0 ≤ T) (x : Rows n p) (i k l : Fin n) (z : Vec p × Vec p) :
    sensitive j T (fun x => d.face (frozen i k z x)) l x ≤ d.invoice n B T j l x := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have bn := zero_le_one.trans sc.one
  have wn : 0 ≤ lowWeight n T j (x l) := by unfold lowWeight ampRow;positivity
  have cp : 0 ≤ regularCost B T := by unfold regularCost;positivity
  unfold sensitive invoice
  by_cases h : x ∈ d.exceptional n B T
  · rw [Set.indicator_of_mem h]
    refine (mul_le_mul_of_nonneg_left (change sc x i k l z
      (R:=3*B*n) (total_value sc _) (by positivity)) wn).trans ?_
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply le_add_of_nonneg_of_le (mul_nonneg cp (fee_nn _ _ _ _))
    have m := mul_le_mul (weight_cap (n:=n) j T (x l)) (price_cap sc (x l))
      (show 0 ≤ d.priceRow n (x l) from sum_nonneg fun _ _ => by positivity) (by positivity)
    have u : (3*B*n+B)^2 ≤ (4*B*n)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_mul_of_one_le_right bn np]) 2
    have y := mul_le_mul u m (fee_nn d j T (x l)) (sq_nonneg _)
    unfold reserveCost;linarith only [y]
  rw [Set.indicator_of_not_mem h,add_zero]
  refine (mul_le_mul_of_nonneg_left (change sc x i k l z
    (base_frozen sc h i k z) (bn.trans (large_ge bn tn))) wn).trans_eq ?_
  unfold regularCost;ring

end Cubic
end Osc
end HD44.Six
