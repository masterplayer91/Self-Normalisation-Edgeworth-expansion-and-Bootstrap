import HD44.RLevelFaceVolume
import HD44.ChartOrthants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open Uniform.Cubic (len len_sq orthant orthant_meas)
open TrialPoly (innerBall ball_meas)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)}
variable {f : (I → ℝ) → ℝ} {C G H : ℝ}

namespace Radial

def weight (x : ℝ) := exp (-|x|/2)

lemma weight_integral : Integrable weight ∧ (∫ x, weight x) = 4 := by
  have neg : Set.EqOn weight (fun x => exp ((1/2)*x)) (Set.Iic 0) := by
    intro x hx
    rw [weight,abs_of_nonpos (Set.mem_Iic.mp hx)]
    congr 1
    ring
  have pos : Set.EqOn weight (fun x => exp ((-1/2)*x)) (Set.Ioi 0) := by
    intro x hx
    rw [weight,abs_of_pos (Set.mem_Ioi.mp hx)]
    congr 1
    ring
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hn : (-1:ℝ)/2 < 0 := by norm_num
  have a := (integrableOn_exp_mul_Iic hp 0).congr_fun neg.symm measurableSet_Iic
  have b := (integrableOn_exp_mul_Ioi hn 0).congr_fun pos.symm measurableSet_Ioi
  have d : Disjoint (Set.Iic (0:ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h k => not_lt_of_ge (Set.mem_Iic.mp h) (Set.mem_Ioi.mp k)
  constructor
  · simpa only [Set.Iic_union_Ioi,integrableOn_univ] using a.union b
  · have e := setIntegral_union d measurableSet_Ioi a b
    rw [Set.Iic_union_Ioi,setIntegral_univ,setIntegral_congr_fun measurableSet_Iic neg,
      setIntegral_congr_fun measurableSet_Ioi pos,integral_exp_mul_Iic hp,
      integral_exp_mul_Ioi hn] at e
    norm_num at e
    exact e

def productWeight (I : Finset (Fin p)) (x : I → ℝ) := ∏ i, weight (x i)

lemma product_integral (I : Finset (Fin p)) :
    Integrable (productWeight I) ∧ (∫ x, productWeight I x) = (4:ℝ)^I.card := by
  constructor
  · exact Integrable.fintype_prod (f:=fun (_ : I) => weight) (fun _ => weight_integral.1)
  · rw [show productWeight I = fun x => ∏ i, weight (x i) by rfl,
      integral_fintype_prod_eq_pow I weight,weight_integral.2,Fintype.card_coe]

lemma product_exp (x : I → ℝ) :
    productWeight I x = exp (-(∑ i,|x i|)/2) := by
  rw [productWeight,←sum_neg_distrib,sum_div,Real.exp_sum]
  rfl

lemma abs_sum (x : I → ℝ) :
    ∑ i, |x i| ≤ √(I.card:ℝ) * len I x := by
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (show 0 ≤ len I x from sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),len_sq]
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ))
    (fun i : I => |x i|)

end Radial

end HD44.Six.Counts.SparseRank.Tiles
