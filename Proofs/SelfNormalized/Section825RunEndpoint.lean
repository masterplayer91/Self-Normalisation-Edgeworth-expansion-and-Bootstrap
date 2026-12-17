import SelfNormalized.Section825RunFTC
import SelfNormalized.Section825RunArms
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

/-- Exact third-order interpolation expansion for the characteristic
function of the original product law, with the full fourth remainder. -/
theorem plane_third_exact (ν:ProbabilityMeasure ℝ) (Y:Fin d → Ω → ℝ) (x:Fin n→Ω)
    (J K:Finset (Fin d)) (z:Plane J K) :
    planeTransform ν 1 Y x ∅ J K z -
      (∑ k∈Finset.range 4, planeLayer ν Y x J K z k 0) =
    ∫ t in (0:ℝ)..1, 4*(1-(t:ℂ))^3 * planeLayer ν Y x J K z 4 t := by
  have one : (1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have zer : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have g:=integral_fourth_identity (startArm ν Y x J K z) (armStep ν Y x J K z) Finset.univ
  rw [layer_eq ν Y x J K z 0 one,initial_layer] at g
  simp_rw [fun k=>layer_eq ν Y x J K z k zer] at g
  refine g.trans (intervalIntegral.integral_congr ?_)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact congrArg (fun q => 4*(1-(t:ℂ))^3*q) (layer_eq ν Y x J K z 4 ht)

def thirdError (ν:ProbabilityMeasure ℝ) (x:Fin n→Fin p→ℝ) (z:RankPlane p):=
  let J:=degreeSlots p 1
  let K:=degreeSlots p 2
  let q:=scaled J K n z
  let Y:=rawFeature p 4
  planeTransform ν 1 Y x ∅ J K q - (∑ k∈Finset.range 4, planeLayer ν Y x J K q k 0)

theorem third_error_id (ν:ProbabilityMeasure ℝ) (x:Fin n→Fin p→ℝ) (z:RankPlane p):
    thirdError ν x z = ∫ α in (0:ℝ)..1, 4*(1-(α:ℂ))^3 *
      (∑D∈(Finset.univ:Finset (Fin n)).powersetCard 4,mixedFourth ν α x D z) := by
  exact plane_third_exact ν (rawFeature p 4) x (degreeSlots p 1) (degreeSlots p 2)
    (scaled _ _ n z)

theorem third_continuous (ν:ProbabilityMeasure ℝ) (x:Fin n→Fin p→ℝ) :
    Continuous (thirdError ν x) := by
  let J:=degreeSlots p 1
  let K:=degreeSlots p 2
  let Y:=rawFeature p 4
  have one : (1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have zer : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have a : Continuous (fun z=>planeTransform ν 1 Y x ∅ J K z -
      (∑ k∈Finset.range 4, planeLayer ν Y x J K z k 0)):=by
    apply (plane_continuous_transform ν one Y x ∅ J K).sub
    apply continuous_finset_sum
    intro k _
    unfold planeLayer
    apply continuous_finset_sum
    intro D _
    refine Continuous.mul ?_ (plane_continuous_transform ν zer Y x D J K)
    unfold pathDifferences
    exact continuous_finset_prod _ (fun i _=>
      (plane_continuous_transform ν one Y x _ J K).sub
      (plane_continuous_transform ν zer Y x _ J K))
  exact a.comp (scaled_continuous J K n)

#print axioms plane_third_exact
#print axioms third_error_id
end SelfNormalized.TwoRunBounds
end
