import HD44.Comparison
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

open GaussianPair (locationCost bit bit_mean bd_bit)

def meanCost (J M δ : ℝ) := scale J 1 * priceConst 1 0 0 M + excConst 1 J 1 M δ

theorem mean_width (en : 0 < η) (mn : 0 ≤ M) (kn : 0 ≤ κ) (kp : 0 < K)
    (price : Prices η M J (locationCost η K) 1 δ) (dp : 0 < δ)
    (std : standardRows P) (spec : spectralBounds P κ K)
    (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p < limit η M K) (mr : M * goalRate n p ≤ 1) :
    ∃ u : Rows n p → ℝ, Measurable u ∧ Integrable u (sample P n) ∧
      (∫ x, u x ∂sample P n) ≤ meanCost J M δ * goalRate n p ∧
      ∀ x, compares x η (u x) := by
  obtain ⟨s,loc,gt,chart⟩ := select mn en kn kp std spec rs
  unfold limit at rs
  obtain ⟨r,sm,l⟩ := smallness mn (lt_min_iff.mp rs).2
  have jp : 0 ≤ J := by linarith [price.base]
  let ω := uniformWeights p
  have dom : dominates ω := fun _ => le_rfl
  let E := excluded P n M 1 δ s (η/4) ω
  let F := toMeasurable (sample P n) E
  have mf : MeasurableSet F := measurableSet_toMeasurable _ _
  have ef : E ⊆ F := subset_toMeasurable _ _
  have prob : (sample P n).real F ≤ excConst 1 J 1 M δ * goalRate n p := by
    unfold F; rw [Measure.real,measure_toMeasurable]
    exact exceptional mn zero_le_one jp dp mom mr r ω
      (observed_tails price mom std mn en r sm gt loc chart)
  have bu := budget_mean (le_refl n) (K:=0) le_rfl mn r.le mom ω
  have i := bu.1.const_mul (scale J 1)
  have j := (bd_bit mf).int (sample P n)
  refine ⟨fun x => scale J 1 * budget n 0 ω x + bit F x,
    (measurable_const.mul (budget_meas _)).add (bd_bit mf).m,i.add j,?_,?_⟩
  · rw [integral_add i j,integral_const_mul,bit_mean _ mf,meanCost,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left bu.2 (by unfold scale;positivity)) prob
  intro x
  dsimp only
  by_cases f : x ∈ F
  · rw [bit,Set.indicator_of_mem f]
    exact simple x en (le_add_of_nonneg_left (shift_positive jp ω x 1))
  rw [bit,Set.indicator_of_not_mem f,add_zero]
  exact compare_good price std mn en r sm l gt loc chart dom (fun q => f (ef q))

/-- Unconditional removal of the large-entry deletion error, simultaneously
for the sample rank and the two actual multiplier laws. The width has mean
at most C D^6/n^2 over all n,p. No lift gap or Cramér hypothesis is used. -/
theorem simultaneous (en : 0 < η) (mn : 0 ≤ M) (kn : 0 ≤ κ) (kp : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], ∀ P : RowLaw p,
    standardRows P → spectralBounds P κ K → Sixth (P:Measure (Vec p)) M →
    ∃ u : Rows n p → ℝ, Measurable u ∧ Integrable u (sample P n) ∧
       (∫ x,u x ∂sample P n) ≤ C*goalRate n p ∧ ∀ x, compares x η (u x) := by
  obtain ⟨J,δ,dp,price⟩ := choose_prices M en K
  let r := min (limit η M K) (1/(1+M))
  have rp : 0 < r := lt_min (limit_pos η M K mn) (by positivity)
  refine ⟨max (meanCost J M δ) r⁻¹,(inv_pos.mpr rp).trans_le (le_max_right _ _),?_⟩
  intro n p nn pp P std spec mom
  by_cases h : goalRate n p < r
  · have u := lt_min_iff.mp h
    have v := (lt_div_iff₀ (by positivity : 0 < 1+M)).mp u.2
    have mr : M*goalRate n p ≤ 1 := by linarith [goal_pos (n:=n) (p:=p)]
    obtain ⟨f,mf,i,b,z⟩ := mean_width en mn kn kp price dp std spec mom u.1 mr
    exact ⟨f,mf,i,b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le),z⟩
  refine ⟨fun _ => 1,measurable_const,integrable_const _,?_,fun x => simple x en le_rfl⟩
  rw [integral_const,measureReal_univ_eq_one,one_smul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le)
  rw [←div_eq_inv_mul];exact (one_le_div rp).mpr (le_of_not_gt h)

end Mill
end HD44.Six
