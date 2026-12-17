import SelfNormalized.Section825RunSmooth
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

def firstEnergy (z:RankPlane p):=∑ i,z.1 i^2

theorem mixed_decay (law:ν=runOneLaw ∨ ν=runTwoLaw) (ha:α∈Icc (0:ℝ) 1)
    {x:Fin n→Fin p→ℝ} (good:PathDamping (rawFeature p 4) a x) (ap:0<a) (z:RankPlane p):
    (∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      ‖mixedFourth ν α x D z‖) ≤
      rowBill x*freqAmp z^12 * exp (-a*min (n:ℝ) (firstEnergy z)) := by
  let J:=degreeSlots p 1
  let K:=degreeSlots p 2
  let v:=scaled J K n z
  unfold rowBill distinctFour
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D hD
  have hd: D.card=4:=(Finset.mem_powersetCard.mp hD).2
  have bd:‖planeTransform ν α (rawFeature p 4) x D J K v‖ ≤
      exp (-a*min (n:ℝ) (firstEnergy z)):=by
    rw [planeTransform_eq]
    refine (good ν law α ha D hd.le _ _).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonpos_left (min_le_min le_rfl ?_) (by linarith)
    rw [plane_energy]
    unfold planeEnergy
    exact le_add_of_nonneg_right (by split <;> positivity)
  unfold mixedFourth
  rw [norm_mul]
  exact mul_le_mul (omitted_price law x D hd z) bd (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _=>pow_nonneg (rowAmp_nn _) _))
      (by positivity))
end SelfNormalized.TwoRunBounds
end
