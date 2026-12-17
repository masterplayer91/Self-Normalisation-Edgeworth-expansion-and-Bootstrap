import HD44.XPower
import HD44.MarkLFCauchy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}


/-- Linear extension used only for polynomial identities. All evaluations
representing moments are checked to be integrals on the integrable subspace. -/
theorem expect_exists (μ : Measure Ω) :
    ∃ E : (Ω → ℂ) →ₗ[ℂ] ℂ, ∀ f, Integrable f μ → E f = ∫ x,f x ∂μ := by
  let V : Submodule ℂ (Ω → ℂ) :=
    { carrier := {f | Integrable f μ}
      add_mem' := fun {_ _} hf hg => Integrable.add hf hg
      zero_mem' := integrable_zero _ _ _
      smul_mem' := fun c _ hf => Integrable.smul c hf }
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x,f.val x ∂μ
      map_add' := fun f g => integral_add (show Integrable f.val μ from f.property)
        (show Integrable g.val μ from g.property)
      map_smul' := fun c f => integral_const_mul c _ }
  obtain ⟨E,he⟩ := L.exists_extend
  exact ⟨E,fun f hf => LinearMap.congr_fun he (⟨f,hf⟩ : V)⟩

def expect (μ : Measure Ω) := (expect_exists μ).choose

theorem expect_eq {f : Ω → ℂ} (h : Integrable f μ) :
    expect μ f = ∫ x, f x ∂μ := (expect_exists μ).choose_spec f h

theorem expect_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℂ) :
    expect μ (fun _ => c) = c := by
  rw [expect_eq (integrable_const _)]
  simp

section
variable {E : (Ω → ℂ) →ₗ[ℂ] ℂ}
theorem E_add (f g : Ω → ℂ) : E (fun x => f x + g x) = E f + E g :=
  E.map_add _ _
theorem E_sub (f g : Ω → ℂ) : E (fun x => f x - g x) = E f - E g :=
  E.map_sub _ _
theorem E_mul (c : ℂ) (f : Ω → ℂ) : E (fun x => c * f x) = c * E f :=
  E.map_smul c _
theorem E_right (f : Ω → ℂ) (c : ℂ) : E (fun x => f x*c) = E f*c := by
  simp only [mul_comm _ c,E_mul]
theorem E_div (f : Ω → ℂ) (c : ℂ) : E (fun x => f x/c) = E f/c := by
  simp only [div_eq_mul_inv,E_right]
theorem E_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℂ) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  simpa only [show (fun x => ∑ i ∈ s, f i x) = (∑ i ∈ s, f i) from
    funext fun _ => (sum_apply ..).symm] using map_sum E f s
end

end HD44.Six.Counts.SparseRank.Pop
