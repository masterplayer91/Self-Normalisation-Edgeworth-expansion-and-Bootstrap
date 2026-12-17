import SelfNormalized.Section818LinearGaussian
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

def maskedLaw (A:Matrix (Fin p) (Fin p) ℝ) (S:Finset (Fin p)) (t:ℝ):=
  maskCDF (standardArray p) S (modulus (correlatedObservation A)) t

theorem masked_price [NeZero p] {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {η r t:ℝ} (up:0<U) (ep:0<η) (rp:0<r) (ru:r≤1) (ht:0≤t)
    (central:curve A t∈Icc η (1-η)) (S:Finset (Fin p)):
    |maskedLaw A S t - affinePartial (intersection (gaussMask A S t)) (truncOrder r)| ≤
       r^2 * sumBudget U η (exp 1):=by
  let R:=gaussMask A S t
  let m:=truncOrder r
  have nn (J):0≤R J:=measureReal_nonneg
  have ri (J):0≤ intersection R J:=by
    exact sum_nonneg fun _ _=>mul_nonneg measureReal_nonneg (by split_ifs<;>norm_num)
  have l:0≤affineLayer (intersection R) m:=sum_nonneg (fun _ _=>ri _)
  obtain ⟨mp,ex⟩:=order_drop rp ru
  have q:=affine_sieve R nn (intersection R) mp
  have emp:R ∅=maskedLaw A S t:=mask_atom_empty _ _ _ _
  rw [emp,abs_of_nonneg l] at q
  simp only [sub_self,abs_zero,sum_const_zero,zero_add] at q
  apply q.trans
  have sumW:(∑J:Finset (Fin p),weight A t (exp 1) J) ≤ sumBudget U η (exp 1):=by
    refine le_trans (sum_le_sum ?_) (weight_bound data fac up ep (exp_nonneg 1) central)
    intro J _
    exact le_mul_of_one_le_right (weight_nn (exp_nonneg 1) A t J)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sumW (sq_nonneg r))
  rw [mul_sum]
  let L:=(univ:Finset (Fin p)).powersetCard m
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun J _ _=>
    mul_nonneg (sq_nonneg r) (weight_nn (exp_nonneg 1) A t J)))
  apply sum_le_sum
  intro J j
  have ed:exp (-(J.card:ℝ))≤r^2:=by rw [(mem_powersetCard.mp j).2];exact ex
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ed (weight_nn (exp_nonneg 1) A t J))
  unfold R
  rw [mask_gauss _ _ ht]
  split_ifs
  · rw [weight,weight,←avg_mul]
    apply avg_le;intro o
    rw [mul_one,mul_pow,←exp_nat_mul,mul_one,exp_neg,inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  · exact mul_nonneg (exp_nonneg _) (weight_nn (exp_nonneg 1) A t J)

end OrdinaryWildThreeHalves.EvenFit
end
