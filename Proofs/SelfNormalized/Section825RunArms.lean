import SelfNormalized.Section825RunLayer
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

open Finset in
theorem plane_restrict (ν : ProbabilityMeasure ℝ) (ha:α∈Icc (0:ℝ) 1)
    (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D:Finset (Fin n))
    (J K : Finset (Fin d)) (z : Plane J K) :
    planeTransform ν α Y x D J K z =
      ∏ i∈univ \ D, planeTransform ν α Y x (univ.erase i) J K z := by
  letI : IsProbabilityMeasure (pathMeasure ν α) := path_prob ν ha
  let F := fun k:Fin n=>pathPhase
    (if k ∈ D then 0 else (∑ j : J,z.1 j * Y j (x k))/√(n:ℝ))
    (if k ∈ D then 0 else (∑ j : K,z.2 j * Y j (x k))/√(n:ℝ))
  change (phi (Measure.pi (fun _ : Fin n=> pathMeasure ν α)) (fun w=>∑ k,F k (w k)))=_
  rw [independent_phases _ F]
  rw [← Finset.prod_subset (s₁:=univ \ D) (subset_univ _) (by
    intro k _ h
    have e:k∈D:=by simpa using h
    simp [F,e,phi,pathPhase])]
  apply Finset.prod_congr rfl
  intro k hk
  rw [lone_factor ν ha]
  simp only [F,if_neg (mem_sdiff.mp hk).2]

variable (ν : ProbabilityMeasure ℝ) (Y:Fin d → Ω → ℝ) (x:Fin n→Ω)
    (J K:Finset (Fin d)) (z:Plane J K)

def startArm (i:Fin n):=planeTransform ν 0 Y x (Finset.univ.erase i) J K z

def armStep (i:Fin n):=planeTransform ν 1 Y x (Finset.univ.erase i) J K z -
  planeTransform ν 0 Y x (Finset.univ.erase i) J K z

theorem arm_affine (i:Fin n) (ha:α∈Icc (0:ℝ) 1) :
    startArm ν Y x J K z i + (α:ℂ)*armStep ν Y x J K z i =
      planeTransform ν α Y x (Finset.univ.erase i) J K z:=by
  have one : (1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have zer : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  rw [startArm,armStep,lone_factor ν ha,lone_factor ν one,lone_factor ν zer,
    path_phi ν ha,path_phi ν one,path_phi ν zer]
  push_cast
  ring

def planeLayer (k:ℕ) (α:ℝ):=∑ D∈(Finset.univ : Finset (Fin n)).powersetCard k,
    pathDifferences ν Y x J K D z * planeTransform ν α Y x D J K z

theorem layer_eq (k:ℕ) (ha:α∈Icc (0:ℝ) 1) :
    layer (startArm ν Y x J K z) (armStep ν Y x J K z) Finset.univ k α =
    planeLayer ν Y x J K z k α := by
  unfold layer planeLayer
  apply Finset.sum_congr rfl
  intro D _
  rw [plane_restrict ν ha Y x D J K z]
  exact congrArg (fun r=>pathDifferences ν Y x J K D z * r)
    (Finset.prod_congr rfl (fun i _=>arm_affine ν Y x J K z i ha))

theorem initial_layer (α:ℝ) :
    planeLayer ν Y x J K z 0 α = planeTransform ν α Y x ∅ J K z := by
  simp [planeLayer,pathDifferences]
end SelfNormalized.TwoRunBounds
end
