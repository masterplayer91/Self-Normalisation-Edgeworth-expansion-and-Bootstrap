import SelfNormalized.Section825RunQuad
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

theorem lone_factor (ν : ProbabilityMeasure ℝ) (ha : α ∈ Icc (0:ℝ) 1)
    (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (i : Fin n)
    (J K : Finset (Fin d)) (z : Plane J K) :
    planeTransform ν α Y x (Finset.univ.erase i) J K z =
      phi (pathMeasure ν α)
      (pathPhase ((∑ j : J,z.1 j * Y j (x i))/√(n:ℝ))
        ((∑ j : K,z.2 j * Y j (x i))/√(n:ℝ))) := by
  letI : IsProbabilityMeasure (pathMeasure ν α) := path_prob ν ha
  let F := fun k:Fin n=>pathPhase
    (if k ∈ Finset.univ.erase i then 0 else (∑ j : J,z.1 j * Y j (x k))/√(n:ℝ))
    (if k ∈ Finset.univ.erase i then 0 else (∑ j : K,z.2 j * Y j (x k))/√(n:ℝ))
  unfold planeTransform
  rw [independent_phases _ F,Finset.prod_eq_single i]
  · simp [F]
  · intro k _ ne
    have m:=Finset.mem_erase.mpr ⟨ne,Finset.mem_univ k⟩
    simp [F,ne,phi,pathPhase]
  simp

def scaled (J K : Finset (Fin d)) (n : ℕ) (z : Plane J K) : Plane J K :=
  (z.1,fun i=>z.2 i/√(n:ℝ))

theorem scaled_continuous (J K : Finset (Fin d)) (n : ℕ) :
    Continuous (scaled J K n) := by unfold scaled; fun_prop

theorem scaled_difference (ν : ProbabilityMeasure ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (i : Fin n) (J K : Finset (Fin d)) (z : Plane J K) :
    let s := (∑ j : J,z.1 j * Y j (x i))/√(n:ℝ)
    let t := (∑ j : K,z.2 j * Y j (x i))/(n:ℝ)
    planeTransform ν 1 Y x (Finset.univ.erase i) J K (scaled J K n z) -
    planeTransform ν 0 Y x (Finset.univ.erase i) J K (scaled J K n z) =
      phi (ν:Measure ℝ) (quadPhase s t) - (exp (-s^2/2):ℂ) := by
  intro s t
  have h : (1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have g : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have e : (∑ j : K,(z.2 j / √(n:ℝ)) * Y j (x i))/√(n:ℝ) = t := by
    unfold t
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
    rw [div_div,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [lone_factor ν h,lone_factor ν g,path_phi ν h,path_phi ν g]
  simp only [scaled,e,sub_self,sub_zero,Complex.ofReal_one,Complex.ofReal_zero,
    one_mul,zero_mul,add_zero,zero_add]
  rfl
end SelfNormalized.TwoRunBounds
end
