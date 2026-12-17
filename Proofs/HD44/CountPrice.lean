import HD44.CountLaw
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

def price (K T z : ℝ) := exp ((((1+z)^K)-1)*(2*dens0*T)/K)

theorem single_le (std : standardRows P) (fac : Factor P F) (loc : Location n p q T)
    (qs : q ≤ s) (j : Fin p) :
    (p:ℝ)*joint (table F s) {j} ≤ 2*dens0*T := by
  rw [singleton std fac]
  have z : gaussTail s ≤ gaussTail q := measureReal_mono fun x h => lt_of_le_of_lt qs h
  apply (mul_le_mul_of_nonneg_left (z.trans (gauss_price loc.sp)) (Nat.cast_nonneg p)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left loc.price (by have := dens0_pos; positivity)

/-- Bound valid for any positive Gaussian level above the common lower
location. The factor is the actual correlation factor. -/
theorem generating_bound (kp : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (qs : q ≤ s) (zn : 0 ≤ Z) :
    generating (table F s) Z ≤ price K T Z := by
  let v := ((1+Z)^K)-1
  have vn : 0 ≤ v := sub_nonneg.mpr (one_le_rpow (by linarith : 1 ≤ 1+Z) kp.le)
  have g := (holder kp law fac s).transform Z zn
  refine g.trans ?_
  let u := fun j : Fin p => v * joint (table F s) {j}
  have un (j) : 0 ≤ u j := mul_nonneg vn (joint_nn (table_nn _ _) _)
  have z : ∏ j, (1+u j)^(K⁻¹) ≤ exp ((∑ j,u j)/K) := by
    rw [sum_div,Real.exp_sum]
    apply prod_le_prod (fun j _ => Real.rpow_nonneg (add_nonneg zero_le_one (un j)) _)
    intro j _
    rw [div_eq_mul_inv,Real.exp_mul]
    apply Real.rpow_le_rpow (add_nonneg zero_le_one (un j)) _ (inv_nonneg.mpr kp.le)
    linarith only [add_one_le_exp (u j)]
  refine z.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ kp.le))
  have t := sum_le_sum (s:=univ) fun j _ => single_le law.std fac loc qs j
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  simp only [u,←mul_sum]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left t pp) vn

theorem all_intersections (kp : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (qs : q ≤ s) (zn : 0 ≤ Z) :
    (∑ J : Finset (Fin p), Z^J.card * (standardArray p).real
      {x | ∀ j ∈ J,s < |correlatedObservation F x j|}) ≤ price K T Z := by
  simp_rw [←joint_eq]
  exact (cover_sum (table F s) Z).le.trans (generating_bound kp law fac loc qs zn)

theorem label_budget (kp : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (qs : q ≤ s) (zn : 0 ≤ Z)
    {a : ℕ → ℝ} (bn : 0 ≤ B) (cn : 0 ≤ C)
    (u : ∀ k : ℕ, (k:ℝ)*a (k+1) ≤ C*B^k) :
    ∑ j, OrdinaryWildThreeHalves.AdaptiveSieve.coeff a (cover (table F s) Z) j ≤ C*price K T (B*Z) :=
  (coeff_total (table_nn _ _) zn u).trans (mul_le_mul_of_nonneg_left
    (generating_bound kp law fac loc qs (mul_nonneg bn zn)) cn)
end Counts
end HD44.Six
