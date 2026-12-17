import HD44.AdaptiveScatter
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

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

def base (M T κ : ℝ) := expBase T κ (radius M) (√T) (exp 4)
def fee (M K T κ : ℝ) := blockPrice 0 T κ * price K T (base M T κ)

theorem base_nn : 0 ≤ base M T κ := exp_base_nn (exp_nonneg _)
theorem fee_nn (kp : 0 < κ) : 0 ≤ fee M K T κ :=
  mul_nonneg (block_price_nn kp) (Real.exp_nonneg _)

theorem hit_cost (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (cl : closeGram P M 4 Y)
    (r : Regime n p M κ) (qu : q ≤ u)
    (ne : I.Nonempty) (bound : I.card ≤ order n p) :
    (exp 4)^I.card * hits Y u I ≤
      blockPrice 0 T κ * cover (table F q) (base M T κ) I := by
  obtain ⟨sys⟩ := system_exists kp law fac ne (scatter_chart mn r cl bound) r.patchable
  have cv (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      (sys.G * sys.G.transpose) i j = gram Y i j / n := by
    rw [sys.cov]; exact if_pos ⟨hi,hj⟩
  have h := one_block kp law fac loc ne (exp_nonneg 4) sys (fun _ => marginAt Y u)
    (fun _ j _ => margin_lower law.std cl r loc qu j) 0
  refine (mul_le_mul_of_nonneg_left (hits_le (r.valid law.std cl) u cv) (by positivity)).trans ?_
  simpa [labelsOf,mixed,base,mul_sum] using h

theorem last_cost (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (cl : closeGram P M 4 Y) (r : Regime n p M κ)
    (qu : q ≤ u) : layer (hits Y u) univ (order n p) ≤ fee M K T κ * goalRate n p := by
  obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
  have hn := block_price_nn (m:=0) (T:=T) kp
  have bound : (exp 4)^(order n p) * layer (hits Y u) univ (order n p) ≤ fee M K T κ := by
    unfold layer fee
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (generating_bound ku law fac loc le_rfl base_nn) hn)
    rw [←cover_sum,mul_sum,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.powersetCard (order n p)))
      (fun J _ _ => mul_nonneg hn (cover_nn (table_nn _ _) base_nn J)))
    apply sum_le_sum
    intro J hJ
    have hj := (mem_powersetCard.mp hJ).2
    have ne := Finset.card_pos.mp (r.pos.trans_eq hj.symm)
    simpa only [hj] using hit_cost mn kp law fac loc cl r qu ne hj.le
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos 4) (order n p))
  refine bound.trans ?_
  rw [mul_comm ((exp 4) ^ _),mul_assoc]
  exact le_mul_of_one_le_right (fee_nn kp) order_rate

end SparseRank
end Counts
end HD44.Six
