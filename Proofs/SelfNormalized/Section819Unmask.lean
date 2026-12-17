import SelfNormalized.Section819MaskLayer
import SelfNormalized.Section819MaskSum
import SelfNormalized.Section819MaskCross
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

/-- All coefficients below are deterministic for each threshold. -/
def fixedRank (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):=
  curve A t+contraction (priceTable n P A Finset.univ t) (gramDiff P x)

theorem fixed_rank_eq [NeZero n] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (x:Rows n p) (t:ℝ):
    fixedRank P A x t=curve A t+
      (∑i,gramScore (priceTable n P A Finset.univ t) P (x i))/(n:ℝ):=by
  rw [fixedRank,apply_rowwise];rfl

def selectionCost (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c s κ U V:ℝ) (x:Rows n p) :=
  maskFactor κ U V * (maskBill A s (maskZ κ U) c x + allWidth n P A s (maskZ κ U) 1 x)

/-- Eliminate column selection from the linear term, uniformly in the radius. -/
theorem remove_selection [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) {V s:ℝ} (tu:|t|≤V*√(logSize n p))
    (st:|min s t-s| * (1+|s|) ≤ 1) (c:ℝ):
    |gramRank P A c x t-fixedRank P A x t|≤selectionCost P A c s κ U V x:=by
  rw [gramRank,fixedRank,add_sub_add_left_eq_sub,priceTable,priceTable,←apply_table,←apply_table]
  refine (mask_response ..).trans ((sum_le_sum
    (fun J _=>mask_layer data kp up A fac x tu st c J)).trans_eq ?_)
  simp only [selectionCost,maskBill,allWidth,mul_add,sum_add_distrib,←mul_sum]

end OrdinaryWildThreeHalves.EvenFit
