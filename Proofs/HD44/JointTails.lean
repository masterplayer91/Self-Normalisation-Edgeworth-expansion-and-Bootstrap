import HD44.Low
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {j k' : Fin p}

open Wild45
theorem support1 : ∀ᵐ w ∂(W₁:Measure ℝ), |w| ≤ 4 := by
  change ∀ᵐ w ∂run1, |w| ≤ 4
  unfold run1 U
  rw [ae_map_iff (by fun_prop : Measurable (fun z : ℝ => 4*z-1)).aemeasurable
    (show MeasurableSet {w:ℝ | |w| ≤ 4} from measurableSet_le measurable_id.abs measurable_const)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  change |4*z-1| ≤ 4
  exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem support2 : ∀ᵐ w ∂(W₂:Measure ℝ), |w| ≤ 4 := by
  change ∀ᵐ w ∂run2, |w| ≤ 4
  have h : √(6:ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold run2
  dsimp only
  rw [ae_add_measure_iff]
  constructor <;> apply Measure.smul_absolutelyContinuous.ae_le <;>
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz <;>
    exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

structure Prices (η M J T A δ : ℝ) : Prop where
  base : 4 ≤ J
  wide : T ≤ J
  obs : millsPrice (observedCost M T) T ≤ J
  fit : millsPrice (wc M T 4) T ≤ J
  exc : 4 + priceConst 1 0 0 M / (η/(8*T)) ≤ J
  room : T*δ ≤ η/8
  minCharge : 1 ≤ A

theorem pen_nn (A : ℝ) (j : Fin p) (x : Rows n p) : 0 ≤ penalty A j x :=
  add_nonneg (extra_nn _ _) (mul_nonneg (exp_nonneg _) (num_nn _ _))

theorem observed_tails (price : Prices η M J T A δ)
    (mom : Sixth (P:Measure (Vec p)) M) (std : standardRows P)
    (mn : 0 ≤ M) (en : 0 < η) (rs : goalRate n p < 1)
    (sm : (4+2*M)*mu n p < 1) (gauss : p * gaussTail s ≤ T)
    (h : Location n p s T) (chart : lowerChart P n M 4 s η) :
    obsTails P n A J s (η/4) := by
  apply obs_retain h.sp.le
  · exact (low_observed mom std mn en (zero_lt_one.trans_le h.Ap) (by norm_num) rs sm gauss
      chart).trans (mul_le_mul_of_nonneg_right price.exc goal_pos.le)
  intro j
  exact (high_observed h mom std mn (zero_le_one.trans price.minCharge) j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right price.obs
      (integral_nonneg (pen_nn _ j))) (Nat.cast_nonneg _))

theorem fitted_tails (price : Prices η M J T A δ)
    (wt : Weight ν) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ 4) (ac : (ν:Measure ℝ) ≪ volume)
    (std : standardRows P) (mn : 0 ≤ M) (en : 0 < η) (rs : goalRate n p < 1)
    (sm : (4+2*M)*mu n p < 1) (l : 1 ≤ logInv n p) (gauss : p*gaussTail s ≤ T)
    (h : Location n p s T) (chart : lowerChart P n M 4 s η)
    {ω : Weights p C} (dom : dominates ω) (g : good P M A δ ω x) :
    fitTails ν x A J s (η/4) := by
  have tn := zero_le_one.trans h.Ap
  have small := (mul_le_mul_of_nonneg_left ((removed_le dom x).trans g.2.2.le) tn).trans price.room
  apply fit_retain h.sp.le
  · exact (low_fitted wt (by norm_num) bn ac std rs sm gauss chart g.1 en.le tn small).trans
      (mul_le_mul_of_nonneg_right price.base goal_pos.le)
  intro j
  exact (high_fitted wt (by norm_num) bn h std g.1 mn l rs price.minCharge j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right price.fit (pen_nn _ j x))
      (Nat.cast_nonneg _))

end Mill
end HD44.Six
