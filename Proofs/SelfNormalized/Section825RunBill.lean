import SelfNormalized.Section825RunPi
import SelfNormalized.Section825RunSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [NeZero p]

def rowBill (x:Fin n→Fin p→ℝ) :=
  (60000:ℝ)^4 / (n:ℝ)^6 * distinctFour (fun y=>rowAmp y^3) x

theorem rowBill_nn (x:Fin n→Fin p→ℝ):0≤rowBill x:=by
  unfold rowBill distinctFour
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun D _=> Finset.prod_nonneg fun i _=>
    pow_nonneg (rowAmp_nn _) _)

/-- The scaled interpolation integrand includes every four-row endpoint
difference and the transform on the remaining rows. -/
def mixedFourth (ν:ProbabilityMeasure ℝ) (α:ℝ) (x:Fin n→Fin p→ℝ)
    (D:Finset (Fin n)) (z:RankPlane p):=
  let J:=degreeSlots p 1
  let K:=degreeSlots p 2
  let v:=scaled J K n z
  pathDifferences ν (rawFeature p 4) x J K D v * planeTransform ν α (rawFeature p 4) x D J K v

theorem omitted_price (law:ν=runOneLaw ∨ ν=runTwoLaw)
    (x:Fin n→Fin p→ℝ) (D:Finset (Fin n)) (hD:D.card=4) (z:RankPlane p):
    let J:=degreeSlots p 1
    let K:=degreeSlots p 2
    ‖pathDifferences ν (rawFeature p 4) x J K D (scaled J K n z)‖ ≤
      ((60000:ℝ)^4/(n:ℝ)^6 * ∏ i ∈ D, rowAmp (x i)^3)*freqAmp z^12 := by
  intro J K
  unfold pathDifferences
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun i _=>norm_nonneg _) (fun i _=>scaled_row_price law x i z)).trans_eq ?_
  have e(i:Fin n): 60000*(freqAmp z*rowAmp (x i)/√(n:ℝ))^3 =
      (60000*freqAmp z^3/(√(n:ℝ))^3)*rowAmp (x i)^3:=by ring
  simp_rw [e]
  rw [Finset.prod_mul_distrib,Finset.prod_const,hD,div_pow,←pow_mul,
    show (3:ℕ)*4=2*6 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem mixed_price (law:ν=runOneLaw ∨ ν=runTwoLaw) (ha:α∈Icc (0:ℝ) 1)
    (x:Fin n→Fin p→ℝ) (z:RankPlane p):
    (∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      ‖mixedFourth ν α x D z‖) ≤ rowBill x*freqAmp z^12 := by
  unfold rowBill distinctFour
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D hD
  unfold mixedFourth
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (plane_norm ν ha _ _ _ _ _ _)).trans
    (omitted_price law x D (Finset.mem_powersetCard.mp hD).2 z)

#print axioms mixed_price
end SelfNormalized.TwoRunBounds
end
