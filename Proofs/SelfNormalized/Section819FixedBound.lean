import SelfNormalized.Section819FixedLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

/-- The auxiliary filter at a negative cutoff has no columns.
It is used only to bound the full linear term. -/
theorem empty_screen [NeZero n] [NeZero p] (x:Rows n p):
    keepColumns (-1) x=∅:=by
  have hn:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have dn:0<logSize n p:=zero_lt_one.trans_le (logSize_ge_one n p)
  ext j; refine iff_of_false ?_ (by simp)
  intro h
  apply (mem_keep _ x j).mp h
  left
  have small (i:Fin n):(-1)*√(n:ℝ)/√(logSize n p)< |x i j|:=
    lt_of_lt_of_le (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      (by positivity)) (by positivity)) (abs_nonneg _)
  simp only [hit,if_pos (small _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n) : 1 ≤ n)

theorem gram_empty [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (x:Rows n p) (t:ℝ):
    gramRank P A (-1) x t=curve A t:=by
  have zero(J:Finset (Fin p)):layerSlope P A ∅ t J=0:=by
    by_cases e:J=∅ <;> simp [layerSlope,e]
  rw [gramRank,empty_screen,priceTable,←apply_table]
  simp [responseSlope,zero]

theorem fixed_bound [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) {V s:ℝ} (tu:|t|≤V*√(logSize n p))
    (st:|min s t-s| * (1+|s|) ≤ 1)
    (ep:0<η) (cent:curve A s∈Icc η (1-η)):
    |fixedRank P A x t-curve A t|≤
      maskFactor κ U V*(sumBudget U η (maskZ κ U)+allWidth n P A s (maskZ κ U) 1 x):=by
  have e:=remove_selection data kp up A fac x tu st (-1)
  rw [gram_empty,abs_sub_comm,selectionCost] at e
  refine e.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mask_factor_nn kp U V))
  apply le_trans _ (weight_bound data fac up ep (maskZ_nn κ U) cent)
  apply sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_left _ (weight_nn (maskZ_nn κ U) ..)
  refine le_trans ?_ (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  split <;>simp

end OrdinaryWildThreeHalves.EvenFit
