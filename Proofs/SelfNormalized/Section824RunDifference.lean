import SelfNormalized.Section824RunLayer
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

variable {Ω : Type*} {d : ℕ} {δ α C : ℝ}

/-- The product of the single-row differences between the two ends
of the interpolation path. For row i all other phases are set to zero. -/
def pathDifferences (ν : ProbabilityMeasure ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (J K : Finset (Fin d)) (D : Finset (Fin n)) (z : Plane J K) :=
  ∏ i ∈ D, (planeTransform ν 1 Y x (Finset.univ.erase i) J K z -
      planeTransform ν 0 Y x (Finset.univ.erase i) J K z)

theorem plane_continuous_transform (ν : ProbabilityMeasure ℝ) (ha : α ∈ Icc (0:ℝ) 1)
    (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D : Finset (Fin n)) (J K : Finset (Fin d)) :
    Continuous (planeTransform ν α Y x D J K) := by
  have cc := (pathTransform_continuous ν ha Y x D).comp (plane_continuous J K)
  simp only [Function.comp_def,planeEmbedding] at cc
  have eq : planeTransform ν α Y x D J K = fun z : Plane J K =>
      pathTransform ν α Y x D (fill J z.1) (fill K z.2) :=
    funext (planeTransform_eq _ _ _ _ _ _ _)
  rw [eq]
  exact cc

theorem plane_norm (ν : ProbabilityMeasure ℝ) (ha : α ∈ Icc (0:ℝ) 1)
    (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D : Finset (Fin n)) (J K : Finset (Fin d))
    (z : Plane J K) : ‖planeTransform ν α Y x D J K z‖ ≤ 1 := by
  letI : IsProbabilityMeasure (pathMeasure ν α) := path_prob ν ha
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => pathMeasure ν α)) :=
    Measure.pi.instIsProbabilityMeasure _
  unfold planeTransform phi
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans ?_
  · exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · simp

/-- The four-difference high-frequency remainder, summed over all
four-row omission sets, with the actual endpoint transforms. -/
theorem four_difference_tail (Y : Fin d → Ω → ℝ) (x : Fin n → Ω)
    (J K : Finset (Fin d)) (m r : ℕ) (hn : 2 ≤ n) (cn : 0 ≤ C)
    (good : PlaneRemainder Y x J K δ (C/(n:ℝ)^(r+4)) m 4)
    (law : ν = runOneLaw ∨ ν = runTwoLaw) (ha : α ∈ Icc (0:ℝ) 1) :
    (∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      ∫ z in planeWindow J K n m α δ, ‖pathDifferences ν Y x J K D z *
        planeTransform ν α Y x D J K z‖) ≤ C/(n:ℝ)^r := by
  letI : NeZero n := ⟨by omega⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  refine omission_layer Y x J K m 4 r 4 le_rfl cn good law ha _ ?_ ?_
  · intro D _
    exact continuous_finset_prod D fun i _ =>
      (plane_continuous_transform ν h₁ Y x (Finset.univ.erase i) J K).sub
        (plane_continuous_transform ν h₀ Y x (Finset.univ.erase i) J K)
  · intro D hd z _
    rw [pathDifferences,norm_prod]
    have eq : (n:ℝ)^4 = ∏ _i ∈ D,(n:ℝ) := by rw [Finset.prod_const,hd]
    rw [eq]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i _
    refine (norm_sub_le ..).trans ((add_le_add (plane_norm ν h₁ Y x _ J K z)
      (plane_norm ν h₀ Y x _ J K z)).trans ?_)
    exact_mod_cast hn

#print axioms four_difference_tail

end SelfNormalized.TwoRunBounds
end
